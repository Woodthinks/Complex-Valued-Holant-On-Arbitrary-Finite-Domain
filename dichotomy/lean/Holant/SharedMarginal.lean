import Holant.SharedSlot
import Holant.SharedDual
import Holant.SharedIdentity

/-! The conditional logarithm as a vector on the original ket. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

variable (f : Config B → ℂ)

def entropyVector (s : Finset I) :=
  slot (view B s) (supportedLog (reduced f (view B s))) f

theorem entropy_eq [DecidableEq X] (A : Bundle B s X) :
    entropyVector f s = slot A (supportedLog (reduced f A)) f := by
  rw [entropyVector,reduced_submatrix f (view B s) A,log_reindex (reduced_psd f A),
    slot_reindex]

theorem entropy_opposite (s : Finset I) : entropyVector f s = entropyVector f sᶜ := by
  let A := view B s
  let J := view B sᶜ
  have he : s = sᶜᶜ := (compl_compl s).symm
  have ha : reduced f A * unfoldAt f A J rfl =
      unfoldAt f A J rfl * (reduced f J)ᵀ := by
    rw [reduced_eq f A J rfl,reduced_eq f J A he,unfold_flip J A f he rfl]
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rfl
  have h := log_intertwine (reduced_psd f A) (reduced_psd f J).transpose _ ha
  rw [log_dual (reduced_psd f J)] at h
  apply unfold_injective A J rfl
  dsimp only [entropyVector]
  rw [unfold_slot,opposite_slot]
  exact h

theorem entropy_empty (hn : NormOne f) : entropyVector f ∅ = 0 := by
  let A : Bundle B ∅ Unit := ⟨fun _ => (),fun _ => ⟨Classical.arbitrary _,rfl⟩,
    fun a b => iff_of_true rfl (fun _ hi => (notMem_empty _ hi).elim)⟩
  have he : reduced f A = 1 := by
    ext x y
    cases x
    cases y
    simpa [Matrix.trace] using reduced_trace f A hn
  have hz : supportedLog (1 : Op Unit) = 0 := by
    let U : Gauge.Rot Unit := 1
    have e : (1 : Op Unit) = (Frame.columns U).diagonal 1 := by
      rw [Frame.columns_diagonal,Corners.rotateDiagonal_one]
    rw [log_frame Matrix.PosSemidef.one _ _ e]
    simp [Frame.diagonal,logarithm]
  rw [entropy_eq f A,he,hz]
  ext a
  simp [slot,kernel]

variable [DecidableEq X] [DecidableEq Y]

theorem entropy_pair (A : Bundle B s X) (J : Bundle B t Y)
    (hd : Disjoint s t) (hu : u = s ∪ t) (hc : (reduced f A).PosDef)
    (hm : Matched (reduced f (A.pair J hd hu))) :
    let R := reduced f (A.pair J hd hu)
    let L := left (((1 : Op X) ⊗ₖ right R) * powerAt (reduced_psd f (A.pair J hd hu)) 0)
    L.PosDef ∧ Commute L (reduced f A) ∧
      entropyVector f s + entropyVector f t - entropyVector f u =
        slot A (supportedLog L) f := by
  let U := A.pair J hd hu
  obtain ⟨hp,ht,he⟩ := hm.logarithms (reduced_psd f U)
    (by rw [reduced_left]; exact hc)
  rw [reduced_left] at ht
  refine ⟨hp,ht,?_⟩
  have hk := slot_cancel U f _ _ he
  rw [Blocks.gap,slot_sub,slot_add,slot_left,slot_right,slot_left,reduced_left,
    reduced_right f A J hd hu] at hk
  rw [entropy_eq f A,entropy_eq f J,entropy_eq f U]
  rw [reduced_right f A J hd hu]
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp hk |>.trans (add_comm _ _))

end Holant.Pauli.Change
