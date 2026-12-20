import Holant.MachineRouteSlotSupport

/-! The observed column has a native identity matrix indexed by numbered
letters. The abstract bridge carries the same identity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix ClassicalSum.Cycle.Transition
open scoped Classical

private theorem abstract_one {A K : Type} [Field K] [d : DecidableEq A] {M : Matrix A A K}
    (h : M = 1) (e : DecidableEq A) : letI := e; M = 1 := by
  have eq : e = d := Subsingleton.elim _ _
  subst e
  exact h

variable {X A K : Type} [Fintype X] [Fintype A] [Nonempty A] [DecidableEq A]
  [Field K] {p : ℕ} [CharP K p] {P Q : Matrix X X K} (s : SlotLift P A) (t : SlotLift Q A)

/-- An invertible measured column gives a step on the original supports. -/
theorem numbered_step (large : Fintype.card A ^ 2 < p)
    (M N : Matrix A A K) (inv : M * N = 1 ∧ N * M = 1) :
    ∃ V, Step P Q V (C (s.bridge t M N) (t.bridge s N M)) True :=
  ⟨s.bridge t M N,s.pure_step t (s.support_of_large large) (t.support_of_large large) M N
    (abstract_one inv.1 (fun a b => Classical.propDecidable (a = b)))
    (abstract_one inv.2 (fun a b => Classical.propDecidable (a = b)))⟩

end Holant.Oracle.Transfer.SlotLift
