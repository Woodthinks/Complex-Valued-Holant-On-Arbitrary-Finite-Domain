import Holant.ClassicalUniformPrefixSpectatorLift

/-! Filtering after a non-product support compression. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing Change
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C D J G H : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype J] [Fintype G] [Fintype H]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq A] [DecidableEq B]
  [DecidableEq C] [DecidableEq D] [DecidableEq J] [DecidableEq G] [DecidableEq H]
  (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
  (W : Matrix Z (G × H) ℂ)

open History

omit [DecidableEq G] in
theorem filtered_register_live [Nonempty J] (R : Op (J × G)) (full : (left R).PosDef) :
    powerAt (History.positivity R (root (left R))⁻¹) 0 ≠ 0 := by
  intro h
  have zero := (powerAt_support (History.positivity R (root (left R))⁻¹)).fixed
  rw [h,Matrix.zero_mul] at zero
  let Q := root (left R)
  have gram : network R * (network R)ᴴ = 0 := by
    have eq := congrArg (expand (paired Q Q)) zero.symm
    rw [History.filtered,expand_comp,paired_mul,show Q * (root (left R))⁻¹ = 1 from
      Matrix.mul_nonsing_inv _ (root_det full),paired,Matrix.conjTranspose_one,
      Matrix.transpose_one,Matrix.one_kronecker_one] at eq
    simpa [Channel.expand] using eq
  have off : (network R)ᴴ = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [Matrix.conjTranspose_conjTranspose,gram,Matrix.trace_zero]
  have net : network R = 0 := by simpa using congrArg Matrix.conjTranspose off
  have null : R = 0 := by
    ext ⟨x,y⟩ ⟨x',y'⟩
    exact congrFun (congrFun net (x,x')) (y,y')
  exact full.isUnit.ne_zero (by rw [null]; ext; simp [left])

variable [Nonempty B] [Nonempty D] [Nonempty H]

omit [DecidableEq Z] in
theorem compressed_filter (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (L : Matrix (A × C) J ℂ) (iso : Lᴴ * L = 1)
    (R : Op (J × G)) (positive : R.PosSemidef) (full : (left R).PosDef)
    {c : ℝ} (hc : 0 < c) {M : Op ((X × Y) × Z)} (pM : M.PosSemidef)
    (eq : M = (c : ℂ) • present (joint U V) W (expand (L ⊗ₖ (1 : Op G)) R)) :
    (powerAt (History.positivity M (powerAt (left_pos pM) (-(1/2)))) 0).submatrix
      (weave X X Y Y) (weave X X Y Y) =
      expand (lift U ⊗ₖ lift V) (expand (spectatorEmbedding L)
        (powerAt (History.positivity R (root (left R))⁻¹) 0)) := by
  rw [present_spectator] at eq
  subst M
  have h := History.scaled_presented_filtered_support
    (composed_iso (joint U V) (joint_iso hu hv) L iso) hw positive full hc
  exact (congrArg (fun P => Matrix.submatrix P (weave X X Y Y) (weave X X Y Y)) h).trans
    (lift_spectator U V L _)

end Holant.Pauli.Slot.Hilbert
