import Holant.MachineRegisteredChartRead
import Holant.MachineArrayTest

/-! A packet line can be recovered by a bounded search whenever the
projector test has one matching index. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle
open scoped Classical

variable {X : Type} {enc : X → Word} {n : X → ℕ}
  (count : Counts enc n)
  (test : ∀ x,Fin (n x) → Prop)
  (read : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (j y).val) →
    Tests code (fun y => test (r y) (j y)))
  (target : ∀ x,Fin (n x))
  (unique : ∀ x j,test x j ↔ j = target x)

include count read unique in
theorem find_unique_index : Counts enc (fun x => (target x).val) := by
  let pred (x : X) (j : Fin (n x)) := decide (test x j)
  have found := (Tape.range count).find (p := pred) (fun r j hr hj =>
    (read r j hr hj.finite).decide)
  have eq (x : X) : (List.finRange (n x)).find? (pred x) = some (target x) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp [pred,unique],(target x).val,by simp,by simp,?_⟩
    intro k hk
    simp [pred,unique,Fin.ext_iff,ne_of_lt hk]
  have output : Tape enc (fun x => Tape.opt (Tape.number (n := n x)))
      (fun x => some (target x)) := found.cong eq
  exact (output.get (fun _ => rfl)).finite

end Holant.Oracle
