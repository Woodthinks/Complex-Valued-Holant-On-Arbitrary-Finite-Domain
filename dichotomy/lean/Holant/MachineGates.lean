import Holant.MachineTraining

/-!
# Finite descriptions of equality gates

The test and the complete menu are accessed from a short name for
the gate. Names of the equality gates are simply copy-coordinate pairs.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {Q : ∀ x, Learning.Oracle (E x) (S x).D}
variable {g : ∀ x, Learning.Gate (S x).D} {gs : ∀ x, List (Learning.Gate (S x).D)}

structure GateAccess (enc : X → Word) (S : X → Schema)
    (g : ∀ x, Learning.Gate (S x).D) : Prop where
  test : Checkable enc S (fun x => (g x).test)
  options : Tape enc (fun x => Tape.array (S x).pins) (fun x => (g x).options)

theorem GateAccess.attach (b : GateAccess enc S g) (h : Callable enc S e Q)
    (a : Catalogued enc S d) : Callable enc S e (fun x => (g x).attach (Q x)) where
  test r v hr hv := (h.test r v hr hv).map₂ (b.test r v hr hv) Bool.and
  ask := by
    intro Y code r p hr hp
    apply (b.options.read r hr).chooseFirst
    intro Z src q t hq ht
    have f := hr.read q hq
    exact ((h.read (r ∘ q) f).slice (a.read _ f) ht).ask id _ (.identity _) (hp.read q hq)

structure GateList (enc : X → Word) (S : X → Schema)
    (gs : ∀ x, List (Learning.Gate (S x).D)) : Prop where
  count : Counts enc (fun x => (gs x).length)
  get : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ)
    (lt : ∀ y, k y < (gs (r y)).length), Computes code (fun y => enc (r y)) →
    Counts code k → GateAccess code (fun y => S (r y)) (fun y => (gs (r y))[k y]'(lt y))
  test : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ),
    Computes code (fun y => enc (r y)) → Counts code k →
    Checkable code (fun y => S (r y))
      (fun y v => ((gs (r y)).take (k y)).all (fun t => t.test v))

theorem GateList.read (b : GateList enc S gs) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    GateList code (fun y => S (r y)) (fun y => gs (r y)) where
  count := b.count.read r hr
  get q k lt hq := b.get (r ∘ q) k lt (hr.read q hq)
  test q k hq := b.test (r ∘ q) k (hr.read q hq)

theorem GateList.of_map {A : X → Type} {a : ∀ x, A x → Word} {l : ∀ x, List (A x)}
    (f : ∀ x, A x → Learning.Gate (S x).D) (h : Tape enc (fun x => Tape.array (a x)) l)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) v →
      GateAccess code (fun y => S (r y)) (fun y => f (r y) (v y))) :
    GateList enc S (fun x => (l x).map (f x)) where
  count := h.count.cong (fun _ => (List.length_map ..).symm)
  get := by
    intro Y code r k lt hr hk
    have z := hf r _ hr ((h.read r hr).getElem hk (fun y => by simpa using lt y))
    simp only [List.getElem_map]
    exact z
  test := by
    intro Y code r k hr hk Z src q v hq hv
    have u := ((h.read r hr).take hk).read q hq
    simp only [← List.map_take,List.all_map]
    apply u.all
    intro W inp w t hw ht
    exact (hf (r ∘ q ∘ w) _ ((hr.read _ hq).read _ hw) ht).test id _ (.identity _)
      (hv.read _ hw)

variable {n : X → ℕ} (h : Catalogued enc S d) (hn : Counts enc n)
include h hn

theorem Catalogued.identify {w : ∀ x, Fin (n x+1) × (S x).I}
    (hw : Tape enc (fun x => ((S x).copies (n x+1)).name) w) :
    GateAccess enc (fun x => (S x).copies (n x+1))
      (fun x => Learning.identify (S x).L (w x).1 (w x).2) := by
  have a := h.copies (hn.add (.const _ 1))
  have b := Tape.copyName (i := fun x => (0 : Fin (n x+1))) (.const _ 0) hw.copyOriginal
  constructor
  · intro Y code r v hr hv
    have z := a.read r hr
    have u : Tape code (fun y => (S (r y)).letter (w (r y)).2)
        (fun y => v y (w (r y))) := z.cell hv (hw.read r hr)
    have j : Tape code (fun y => (S (r y)).letter (w (r y)).2)
        (fun y => v y (0,(w (r y)).2)) := z.cell hv (b.read r hr)
    exact (u.eq j (fun y => (S (r y)).distinct _)).test
      (fun _ => by simp only [Learning.identify,decide_eq_true_eq])
  · unfold Learning.identify
    apply (h.letters hw.copyOriginal).map
    intro Y code r u hr hu
    have z := a.read r hr
    exact z.combine (z.onlyAt (hw.read _ hr) hu) (z.onlyAt (b.read _ hr) hu)

theorem Catalogued.joins :
    GateList enc (fun x => (S x).copies (n x+1)) (fun x => Learning.joins (S x).L (n x)) := by
  let l := fun x => (List.finRange (n x+1)).flatMap (fun i => (S x).L.indices.map (Prod.mk i))
  have a : Tape enc (fun x => Tape.array ((S x).copies (n x+1)).name) l := by
    apply (Tape.range (hn.add (.const _ 1))).flatMap
    intro Y code r i hr hi
    apply (h.indices.read r hr).map
    intro Z src q j hq hj
    exact Tape.copyName (i := fun z => i (q z)) (hi.read _ hq) hj
  have z := GateList.of_map (S := fun x => (S x).copies (n x+1))
    (fun x w => Learning.identify (S x).L w.1 w.2) a
    (fun r _ hr hw => (h.read r hr).identify (hn.read _ hr) hw)
  have eq : (fun x => (l x).map (fun w => Learning.identify (S x).L w.1 w.2)) =
      (fun x => Learning.joins (S x).L (n x)) := by
    funext x
    dsimp only [l]
    rw [List.map_flatMap]
    simp [Learning.joins,Function.comp_def]
  rw [← eq]
  exact z

end Holant.Oracle
