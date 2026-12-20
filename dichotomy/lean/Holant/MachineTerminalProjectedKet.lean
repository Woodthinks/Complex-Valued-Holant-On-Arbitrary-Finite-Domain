import Holant.MachineTerminalBlockSupport
import Holant.ClassicalArrayTable

/-! The physical projected vertex and its local ket have identical
support, independently of the reciprocal frames used to compress it. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Slot.Array
open Matrix Channel Change Conditional
open scoped Classical

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)] [∀ i,DecidableEq (B i)]
  [∀ i,Fintype (J i)] {E : ∀ i,J i → Op (B i)}
  (L : ∀ i,Grid (E i)) (f : Config B → ℂ) (a : Config J)

omit [∀ (i : H), Nonempty (B i)] [(i : H) → DecidableEq (B i)] [(i : H) → Fintype (J i)] in
theorem localKet_zero_iff_project : localKet L f a = 0 ↔ project E f a = 0 := by
  constructor
  · intro zero
    rw [← restore L f a,zero,Matrix.mulVec_zero]
  · intro zero
    have h := congrArg (fun z => (chart L a)ᴴ *ᵥ z) zero
    rw [← restore L f a,Matrix.mulVec_mulVec,show (chart L a)ᴴ * chart L a = 1 from (grid L).iso a,Matrix.one_mulVec,
      Matrix.mulVec_zero] at h
    exact h

end Holant.Pauli.Slot.Array

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl Pauli Pauli.Change Pauli.Conditional
open scoped Classical

variable {D C W : Type} [Fintype D] [DecidableEq D] [Fintype C] [Fintype W]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) {A : C → Type} [∀ e,Fintype (A e)]
  (U : ∀ e,Matrix D (A e) ℂ) (V : ∀ e,Matrix (A e) D ℂ)
  (P : C → Matrix D D ℂ) (uv : ∀ e,U e * V e = P e)

include uv
omit [DecidableEq D] [Fintype C] [Fintype W]

theorem projectedVertex_eq_sector (f : Input ℂ D I) (v : W) :
    projectedVertex pin U V f v =
      Oracle.Chart.Weyl.kron (fun i => if dual pin v i then (P (edge pin v i))ᵀ
        else P (edge pin v i)) *ᵥ f v := by
  unfold projectedVertex
  congr 2
  funext i
  unfold incidenceRead incidenceWrite
  by_cases side : dual pin v i = true
  · simp only [ite_eq_left side,← Matrix.transpose_mul,uv]
  · simp only [ite_eq_right side,uv]

theorem projectedVertex_eq_branch (f : Input ℂ D I) (v : W)
    {J : I v → Type} [∀ i,Fintype (J i)] (E : ∀ i,J i → Matrix D D ℂ)
    (a : Pauli.Change.Config J)
    (sector : ∀ i,E i (a i) = if dual pin v i then (P (edge pin v i))ᵀ
      else P (edge pin v i)) :
    projectedVertex pin U V f v = Pauli.Conditional.project E (f v) a := by
  rw [projectedVertex_eq_sector pin U V P uv]
  unfold Pauli.Conditional.project Pauli.Conditional.family
  congr 1
  ext x y
  simp only [Oracle.Chart.Weyl.kron,Pauli.Change.kron,Matrix.of_apply,sector]

/-- A nonzero residue coefficient forces the actual physical sector
ket to be nonzero at the same vertex. -/
theorem residue_compressed_ket_live [Nonempty D] {k : Type} [Field k]
    (ν : Descent.Place k) (f : Input ℂ D I) (v : W)
    (vu : ∀ e,V e * U e = 1)
    {J : I v → Type} [∀ i,Fintype (J i)] (E : ∀ i,J i → Matrix D D ℂ)
    (a : Pauli.Change.Config J) (L : ∀ i,Pauli.Slot.Grid (E i))
    (sector : ∀ i,E i (a i) = if dual pin v i then (P (edge pin v i))ᵀ
      else P (edge pin v i))
    (residue : (∀ i : I v,A (edge pin v i)) → k)
    (along : ∀ z,Oracle.Chart.Transfer.Scalar ν (compressActive pin U V f v z) (residue z))
    (live : residue ≠ 0) : Pauli.Slot.Array.localKet L (f v) a ≠ 0 := by
  have compressed : compressActive pin U V f v ≠ 0 :=
    Oracle.Chart.Transfer.Scalar.function_source_ne_zero along live
  intro zero
  apply compressed
  apply (compressActive_zero_iff_projected pin U V vu f v).mpr
  rw [projectedVertex_eq_branch pin U V P uv f v E a sector]
  exact (Pauli.Slot.Array.localKet_zero_iff_project L (f v) a).mp zero

end Holant.Channel.Filtration.Physical
