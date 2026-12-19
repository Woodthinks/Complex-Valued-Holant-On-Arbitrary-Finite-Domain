import Holant.MachineArray
import Holant.MachineOption
import Mathlib.Data.List.Basic

/-! Finite list comprehensions and filtering at the bit level. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding

variable {X : Type} {enc : X → Word}
variable {A B : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word}
variable {l : ∀ x, List (A x)} {s : ∀ x, List (List (A x))} {v : ∀ x, Option (A x)}

theorem toList (h : Tape enc (fun x => opt (a x)) v) :
    Tape enc (fun x => array (a x)) (fun x => (v x).toList) := by
  apply (h.elimOption (fun _ t => [t]) (.nil _ a) (fun _ _ _ ht => ht.singleton)).cong
  intro x
  cases v x <;> rfl

theorem pack_flat {A : Type} (a : A → Word) (s : List (List A)) :
    (s.map (fun l => pack (l.map a))).flatten = pack (s.flatten.map a) := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons,List.map_append,pack_append]

theorem flatten (h : Tape enc (fun x => array (array (a x))) s) :
    Tape enc (fun x => array (a x)) (fun x => (s x).flatten) := by
  let k := fun x => (s x).length
  have ha := Builds.base (ε := false) (ok := fun _ => True) enc k
  have ht := (h.read Sigma.fst ha).getIndex (i := fun y => y.2) (Unary.index _ _)
  have hl := Unary.sum (fun x i => ((s x).get i).length) h.count ht.count
  have hp := Builds.collect (fun x i => pack (((s x).get i).map (a x))) h.count ht.packed
  apply (hl.field hp).congr
  intro x
  unfold array
  congr 1
  · congr 1
    dsimp only
    rw [← Fin.sum_ofFn, List.length_flatten]
    change (List.ofFn (List.length ∘ (s x).get)).sum = _
    rw [← List.map_ofFn,List.ofFn_get]
  · change (List.ofFn ((fun u => pack (List.map (a x) u)) ∘ (s x).get)).flatten = _
    rw [← List.map_ofFn,List.ofFn_get,pack_flat]

theorem flatMap (h : Tape enc (fun x => array (a x)) l) {f : ∀ x, A x → List (B x)}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => array (b (r y))) (fun y => f (r y) (t y))) :
    Tape enc (fun x => array (b x)) (fun x => (l x).flatMap (f x)) :=
  (h.map (f := f) hf).flatten.cong (fun _ => List.flatMap_def.symm)

theorem filterMap (h : Tape enc (fun x => array (a x)) l) {f : ∀ x, A x → Option (B x)}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => opt (b (r y))) (fun y => f (r y) (t y))) :
    Tape enc (fun x => array (b x)) (fun x => (l x).filterMap (f x)) :=
  (h.flatMap (f := fun x v => (f x v).toList)
    (fun r t hr ht => (hf r t hr ht).toList)).cong
    (fun _ => (List.filterMap_eq_flatMap_toList _ _).symm)

theorem filter (h : Tape enc (fun x => array (a x)) l) {f : ∀ x, A x → Bool}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tests code (fun y => f (r y) (t y))) :
    Tape enc (fun x => array (a x)) (fun x => (l x).filter (f x)) := by
  apply (h.filterMap (f := fun x v => if f x v then Option.some v else Option.none)
    (fun r t hr ht => choose ((hf r t hr ht).map (· = true)) ht.some (.none _ _))).cong
  intro x
  induction l x with
  | nil => rfl
  | cons v s ih => cases h : f x v <;> simp [h,ih]

end Holant.Oracle.Tape
