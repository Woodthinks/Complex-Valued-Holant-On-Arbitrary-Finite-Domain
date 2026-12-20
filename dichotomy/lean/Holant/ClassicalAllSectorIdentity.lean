import Holant.ClassicalTerminalIdentitySlot
import Holant.ClassicalHistoryDependentLines

/-! A block read supplies a controlled identity line in every block,
on the very same history register. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Conditional
open scoped Classical Kronecker

variable {C D A X I K : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X] [Fintype I] [Fintype K] [DecidableEq K]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A}
  {Q : Placement C D X} {E : I → Op A} {B : K → Op X}
  (H : Physical S) (history : Code S P E) (block : Code S Q B)
  (origin : I → K) (read : Reads S P E Q B origin)

include H history block read in
omit [DecidableEq K] in
theorem controlled_matrixIdentity :
    (P.pair ((Physical.matrices Q).pair (Physical.matrices Q))).Allows S
      (Register.control E (fun i => Register.control
        (fun _ : Unit => Code.matrixIdentity (E := B) (origin i))
        (fun _ : Unit => Code.matrixIdentity (E := B) (origin i)))) := by
  have single : Reads S P E (Physical.matrices Q) (Code.matrixIdentity (E := B)) origin :=
    read.control H block (block.reads_matrixIdentity H)
  have twice := Conditional.fiber H history.sectors single single
  simpa [Register.control,Fintype.sum_unique] using twice

include H block in
omit [Fintype I] in
theorem matrixIdentity_single_sectors (i : I) :
    Sectors (fun _ : Unit => Code.matrixIdentity (E := B) (origin i)) := by
  have code := block.matrixIdentity_code H
  exact ⟨fun _ => code.sectors.adj _,fun _ => code.sectors.idem _,
    fun x y ne => (ne (Subsingleton.elim x y)).elim,fun _ => code.sectors.live _⟩

end Holant.Pauli.Display
