import Holant.ChannelProduct
import Holant.ChannelEdge

/-!
# Controlled measurements

Two external register wires control operators on a common workspace.
Taking the trace of the workspace leaves a genuine table on the two
registers. The calculation covers both the leakage test and the channel
weight used to detect transitions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Mixing (firstThird lastTwo)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {F : I → Op X}

/-- Two external controls with a common workspace. -/
def measure (F : I → Op X) (P Q : I → Op Y) (N : Op Y) :=
  firstThird X (control F P) * ((1 : Op (X × X)) ⊗ₖ N) * lastTwo X (control F Q)

omit [DecidableEq I] [DecidableEq Y] in
theorem Resolution.measure_eq (h : Resolution F) (P Q : I → Op Y) (N : Op Y) :
    measure F P Q N = control (pairLabels F) (fun p => P p.1 * N * Q p.2) := by
  rw [measure,h.placeFirst,h.placeLast,← h.pairs.control_const,h.pairs.control_mul,
    h.pairs.control_mul]

omit [DecidableEq I] [DecidableEq Y] in
theorem Resolution.cross_eq (h : Resolution F) (P : I → Op Y) (M N : Op Y) :
    table F (cross P M N) = Channel.left ((measure F P P M)ᴴ * measure F P P N) := by
  rw [table_eq,h.measure_eq,h.measure_eq,control_adj _ _ h.pairs.adj,
    h.pairs.control_mul,control_trace]
  rfl

omit [DecidableEq I] in
theorem Resolution.sample (h : Resolution F) (P Q : I → Op Y) (M : Op (Y × Y)) :
    table F (Matrix.of fun i j => trace (Mᴴ * (P i ⊗ₖ Q j) * M)) =
      Channel.left (((1 : Op (X × X)) ⊗ₖ Mᴴ) * firstThird X (control F (fstSlot P)) *
        lastTwo X (control F (sndSlot Q)) * ((1 : Op (X × X)) ⊗ₖ M)) := by
  rw [table_eq,h.placeFirst,h.placeLast,← h.pairs.control_const,← h.pairs.control_const,
    h.pairs.control_mul,h.pairs.control_mul,h.pairs.control_mul,control_trace]
  apply congrArg (controlled _)
  funext p
  simp only [tab,of_apply,fstSlot,sndSlot,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P p.1 ⊗ₖ _),← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] in
theorem control_fst (F : I → Op X) (P : I → Op Y) :
    control F (fstSlot P) = (control F P ⊗ₖ (1 : Op Y)).submatrix
      (Equiv.prodAssoc X Y Y).symm (Equiv.prodAssoc X Y Y).symm := by
  ext ⟨x,y,u⟩ ⟨z,t,v⟩
  simp only [control,fstSlot,submatrix_apply,Equiv.prodAssoc_symm_apply,Matrix.sum_apply,
    kronecker_apply,Finset.sum_mul,mul_assoc]

omit [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] in
theorem control_snd (F : I → Op X) (P : I → Op Y) :
    control F (sndSlot P) = (control F (fstSlot P)).submatrix
      ((Equiv.refl X).prodCongr (Equiv.prodComm Y Y))
      ((Equiv.refl X).prodCongr (Equiv.prodComm Y Y)) := by
  ext ⟨x,y,u⟩ ⟨z,t,v⟩
  simp only [control,fstSlot,sndSlot,submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.sum_apply,kronecker_apply,mul_comm]

end Holant.Channel.Register