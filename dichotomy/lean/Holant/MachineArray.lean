import Holant.MachineTape

/-! Lists of variable-size records. The number of records is prefixed
in unary and payloads use the standard self-delimiting vector format. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding

variable {X : Type} {enc : X → Word} {n : X → ℕ}
variable {A B : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word}
variable {l t : ∀ x, List (A x)} {v : ∀ x, A x}

theorem count (h : Tape enc (fun x => array (a x)) l) :
    Counts enc (fun x => (l x).length) := h.build.fst

theorem packed (h : Tape enc (fun x => array (a x)) l) :
    Computes enc (fun x => pack ((l x).map (a x))) := h.build.snd

theorem getElem (h : Tape enc (fun x => array (a x)) l)
    (hn : Counts enc n) (lt : ∀ x, n x < (l x).length) :
    Tape enc a (fun x => (l x)[n x]'(lt x)) := by
  apply (h.packed.getPacked hn (fun x => by simpa using lt x)).congr
  intro x
  simp

theorem getIndex (h : Tape enc (fun x => array (a x)) l)
    {i : ∀ x, Fin (l x).length} (hi : Counts enc (fun x => (i x).val)) :
    Tape enc a (fun x => (l x).get (i x)) := h.getElem hi (fun x => (i x).isLt)

theorem ofFn {f : ∀ x, Fin (n x) → A x} (hn : Counts enc n)
    (hf : Tape (atIndex enc n) (fun y => a y.1) (fun y => f y.1 y.2)) :
    Tape enc (fun x => array (a x)) (fun x => List.ofFn (f x)) := by
  apply (hn.field (Builds.collect_vector (fun x i => a x (f x i)) hn hf)).congr
  intro x
  simp only [array,List.map_ofFn,List.length_ofFn,vector,Function.comp_def]

theorem of_get (hn : Counts enc (fun x => (l x).length))
    (hf : Tape (atIndex enc (fun x => (l x).length)) (fun y => a y.1)
      (fun y => (l y.1).get y.2)) :
    Tape enc (fun x => array (a x)) l := by
  apply (ofFn (f := fun x => (l x).get) hn hf).cong
  intro x
  simp

theorem range (hn : Counts enc n) :
    Tape enc (fun x => array (number (n := n x))) (fun x => List.finRange (n x)) :=
  ofFn (f := fun _ => id) hn (Unary.index _ _)

theorem nil (enc : X → Word) (a : ∀ x, A x → Word) :
    Tape enc (fun x => array (a x)) (fun _ => []) := Builds.const _ (push [] [])

theorem cons (h : Tape enc a v) (g : Tape enc (fun x => array (a x)) l) :
    Tape enc (fun x => array (a x)) (fun x => v x :: l x) :=
  (g.count.add (.const _ 1)).field (h.build.field g.packed)

theorem singleton (h : Tape enc a v) :
    Tape enc (fun x => array (a x)) (fun x => [v x]) := h.cons (.nil _ _)

theorem pack_append (l t : List Word) : pack (l ++ t) = pack l ++ pack t := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,pack,pack,ih,push_append]

theorem append (h : Tape enc (fun x => array (a x)) l)
    (g : Tape enc (fun x => array (a x)) t) :
    Tape enc (fun x => array (a x)) (fun x => l x ++ t x) := by
  apply ((h.count.add g.count).field (h.packed.append g.packed)).congr
  intro x
  simp only [array,List.length_append,List.map_append,pack_append]

theorem map (h : Tape enc (fun x => array (a x)) l) {f : ∀ x, A x → B x}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => b (r y)) (fun y => f (r y) (t y))) :
    Tape enc (fun x => array (b x)) (fun x => (l x).map (f x)) := by
  let k := fun x => (l x).length
  have ha := Builds.base (ε := false) (ok := fun _ => True) enc k
  have ht := (h.read Sigma.fst ha).getIndex (i := fun y => y.2) (Unary.index _ _)
  apply (ofFn (f := fun x i => f x ((l x).get i)) h.count (hf Sigma.fst _ ha ht)).cong
  intro x
  rw [show (fun i => f x ((l x).get i)) = (f x) ∘ (l x).get from rfl,← List.map_ofFn]
  simp

end Holant.Oracle.Tape
