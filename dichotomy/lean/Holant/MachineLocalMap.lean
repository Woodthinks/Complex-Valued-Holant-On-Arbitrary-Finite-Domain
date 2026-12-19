import Holant.MachineFork

/-! Exhaustive enumeration of endomaps on a single bounded sort. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

def Schema.localMap (S : Schema) (i : S.I) (γ : S.D i → S.D i) : Word :=
  Tape.array (Tape.pair (S.letter i) (S.letter i)) ((S.L.values i).map (fun v => (v,γ v)))

theorem Schema.mapSize (S : Schema) {d : ℕ} (h : S.width d) (i : S.I) (γ : S.D i → S.D i) :
    (S.localMap i γ).length ≤ recordsSize d (fieldSize d d) := by
  apply Tape.array_bound _ _ (by rw [List.length_map]; exact (h i).1)
  intro v _
  rw [Tape.pair,push_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((h i).2 _)) _) ((h i).2 _)

theorem map_lookup {A : Type} [DecidableEq A] (l : List A) (γ : A → A) (v : A)
    (hv : v ∈ l) :
    (((l.map (fun z => (z,γ z))).find? (fun w => decide (w.1 = v))).map Prod.snd).getD v =
      γ v := by
  cases e : (l.map (fun z => (z,γ z))).find? (fun w => decide (w.1 = v)) with
  | none =>
    have t := List.find?_eq_none.mp e (v,γ v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    simp at t
  | some w =>
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some e)
    have k := List.find?_some e
    have t : z = v := of_decide_eq_true k
    subst z
    rfl

theorem allMaps_size {A : Type} [DecidableEq A] (l t : List A) :
    (Learning.allMaps l t).length = l.length ^ t.length := by
  induction t with
  | nil => simp [Learning.allMaps]
  | cons u t ih =>
    rw [Learning.allMaps,List.length_cons,pow_succ,← ih]
    generalize Learning.allMaps l t = s
    clear ih
    induction s with
    | nil => simp
    | cons a s ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,add_comm]

namespace Catalogued
variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {i : ∀ x, (S x).I}
variable {γ : ∀ x, (S x).D (i x) → (S x).D (i x)} {v : ∀ x, (S x).D (i x)}
variable (g : Catalogued enc S d) (hi : Tape enc (fun x => (S x).name) i)
include g hi

theorem localMap
    (h : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, (S (r y)).D (i (r y))),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).letter (i (r y))) t →
      Tape code (fun y => (S (r y)).letter (i (r y))) (fun y => γ (r y) (t y))) :
    Tape enc (fun x => (S x).localMap (i x)) γ :=
  (g.letters hi).map (f := fun x z => (z,γ x z))
    (b := fun x => Tape.pair ((S x).letter (i x)) ((S x).letter (i x)))
    (fun r t hr ht => ht.of_pair (h r t hr ht))

omit g hi in
theorem letterApply (hγ : Tape enc (fun x => (S x).localMap (i x)) γ)
    (hv : Tape enc (fun x => (S x).letter (i x)) v) :
    Tape enc (fun x => (S x).letter (i x)) (fun x => γ x (v x)) := by
  have m : Tape enc (fun x => Tape.array (Tape.pair ((S x).letter (i x)) ((S x).letter (i x))))
      (fun x => ((S x).L.values (i x)).map (fun t => (t,γ x t))) := hγ
  have t := m.find (p := fun x w => decide (w.1 = v x))
    (fun r _ hr hw => (hw.fst.eq (hv.read r hr) (fun _ => Schema.distinct _ _)).decide)
  have e := t.mapOption (b := fun x => (S x).letter (i x)) (f := fun _ => Prod.snd)
    (fun _ _ _ hu => hu.snd)
  exact (e.getD hv).cong (fun x => map_lookup _ _ _ ((S x).L.full _ _))

theorem allMaps : Tape enc (fun x => Tape.array ((S x).localMap (i x)))
    (fun x => Learning.allMaps ((S x).L.values (i x)) ((S x).L.values (i x))) := by
  have l := g.letters hi
  have z := g.localMap hi (γ := fun _ => id) (fun _ _ _ hv => hv)
  refine l.suffixes (fun x => Learning.allMaps ((S x).L.values (i x))) z.singleton ?_
    (.const _ (recordsSize ((d+1)^d) (recordsSize d (fieldSize d d)))) ?_
  · intro Y code r a _ hr ha _ prev
    simp only [Learning.allMaps]
    apply prev.flatMap
    intro Z src q f hq hf
    apply (l.read (r ∘ q) (hr.read q hq)).map
    intro W input s b hs hb
    have k := (hr.read q hq).read s hs
    apply (g.read (r ∘ q ∘ s) k).localMap (hi.read _ k)
    intro V bytes w t hw ht
    have m := (letterApply ((hf.read s hs).read w hw) ht)
    have u := (ha.read q hq).read (s ∘ w) (hs.read w hw)
    apply (Tape.choose (ht.eq u (fun _ => Schema.distinct _ _)) (hb.read _ hw) m).cong
    intro y
    simp [Function.update_apply]
  · intro x k _
    apply Tape.array_bound _ _ _ (fun t _ => (S x).mapSize (g.narrow x) _ t)
    rw [allMaps_size]
    have t := (g.narrow x (i x)).1
    exact (Nat.pow_le_pow_left (t.trans (Nat.le_succ _)) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [List.length_drop]; omega))

theorem choices {w : ∀ x, (S x).D (i x)}
    (hv : Tape enc (fun x => (S x).letter (i x)) v)
    (hw : Tape enc (fun x => (S x).letter (i x)) w) :
    Tape enc (fun x => Tape.array ((S x).localMap (i x)))
      (fun x => Learning.choices (S x).L (i x) (v x) (w x)) := by
  unfold Learning.choices
  apply (g.allMaps hi).filter
  intro Y code r f hr hf
  exact ((letterApply hf (hv.read _ hr)).eq
    (hw.read r hr) (fun _ => Schema.distinct _ _)).decide

end Catalogued
end Holant.Oracle
