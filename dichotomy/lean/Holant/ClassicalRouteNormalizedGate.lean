import Holant.ClassicalRouteSpectrum
import Holant.ClassicalRouteReturnPolar
import Holant.ClassicalRoutePhysicalReference

/-! A weighted return whose blocks are proportional to unitaries has an
allowed unitary polar factor on the occupied space. Each block keeps its
original slot operator up to a nonzero scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Holant.Cook.Directed Conditional Display Assembly Gauge
open scoped Classical MatrixOrder ComplexOrder

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
  {E A B : J → Op X} {z w : J → ℂ}

omit [DecidableEq X] in
theorem block_product (hE : Sectors E) (ha : ∀ j, A j * E j = A j) (hb : ∀ j, E j * B j = B j) :
    (∑ j, z j • A j) * (∑ j, w j • B j) = ∑ j, (z j * w j) • (A j * B j) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul,← ha j,Matrix.mul_assoc,block_apply hE hb,Matrix.mul_smul,smul_smul,ha j]

variable {C D Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype Y] [DecidableEq Y] {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D X}

theorem weighted_polar (H : Physical S) (hE : Sectors E) (U : Matrix X Y ℂ) (hi : Uᴴ * U = 1)
    (htotal : ∑ j, E j = U * Uᴴ) (ha : ∀ j, E j * A j = A j) (ha' : ∀ j, A j * E j = A j)
    (d : J → ℂ) (hd : ∀ j, 0 < d j) (hgram : ∀ j, (A j)ᴴ * A j = d j • E j)
    (hz : ∀ j, z j ≠ 0) (hg : P.Allows S (∑ j, z j • A j)) :
    ∃ R : Rot Y, R.val ∈ returns P S U ∧ ∃ w : J → ℂ, (∀ j, w j ≠ 0) ∧
      expand U R.val = ∑ j, w j • A j := by
  let T := ∑ j, z j • A j
  let b := fun j => (star (z j) * z j) * d j
  have hb (j : J) : 0 < b j := by
    apply mul_pos _ (hd j)
    exact lt_of_le_of_ne (star_mul_self_nonneg _) (mul_ne_zero (star_ne_zero.mpr (hz j)) (hz j)).symm
  have hs (j : J) : (A j)ᴴ * E j = (A j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,hE.adj] using congrArg Matrix.conjTranspose (ha j)
  have hG : Tᴴ * T = Display.diag E b := by
    simp only [T,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul]
    rw [block_product hE hs ha]
    simp only [Display.diag,b,hgram,smul_smul]
  let hB : (Display.diag E b).PosSemidef := diag_pos hE (fun j => (hb j).le)
  let K := powerAt hB (-(1/2))
  let Q := T*K
  have hK : K = Display.diag E (fun j => powerSpecialization (-(1/2)) (b j)) := diag_power hE hb _
  have hQ : Q = ∑ j, (z j * powerSpecialization (-(1/2)) (b j)) • A j := by
    simp only [Q,T,hK,Display.diag,block_product hE ha' hE.idem,ha']
  have hgQ : P.Allows S Q := by
    apply hg.mul
    change P.Allows S (powerAt hB (-(1/2)))
    apply H.supported_power
    rw [← hG]
    exact (hg.adjoint H.adjoint).mul hg
  have hQstar : Qᴴ * Q = U * Uᴴ := by
    have hKs : Kᴴ = K := (powerAt_pos hB _).isHermitian.eq
    have eq : Qᴴ * Q = K * (Tᴴ * T) * K := by
      change (T*K)ᴴ * (T*K) = _
      simp only [Matrix.conjTranspose_mul,hKs,Matrix.mul_assoc]
    rw [eq,hG,← powerAt_one hB,show K = powerAt hB (-(1/2)) from rfl,powerAt_mul,powerAt_mul,
      show -(1/2:ℝ)+1+ -(1/2) = 0 by norm_num,diag_zero hE hb,Display.diag_one,htotal]
  have hL : (U * Uᴴ) * Q = Q := by
    rw [← htotal,hQ,Matrix.sum_mul]
    exact Finset.sum_congr rfl fun j _ => block_apply hE ha j
  have hR : Q * (U * Uᴴ) = Q := by
    rw [← htotal,hQ,Matrix.mul_sum]
    exact Finset.sum_congr rfl fun j _ => block_reverse hE ha' j
  let M := Uᴴ * Q * U
  have hm : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ (Q*U),← Matrix.mul_assoc (U*Uᴴ) Q U,hL,
      ← Matrix.mul_assoc Qᴴ Q U,hQstar,Matrix.mul_assoc U Uᴴ U,hi,Matrix.mul_one,hi]
  let R : Rot Y := ⟨M,Matrix.mem_unitaryGroup_iff'.mpr (by rwa [Matrix.star_eq_conjTranspose])⟩
  refine ⟨R,returns.compress hgQ hL hR,fun j => z j * powerSpecialization (-(1/2)) (b j),?_,?_⟩
  · intro j
    apply mul_ne_zero (hz j)
    simp only [powerSpecialization,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk,ite_eq_right (hb j).ne',
      Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hb j).ne') _).ne'
  change Channel.expand U (Uᴴ * Q * U) = _
  rw [Channel.expand,← Matrix.mul_assoc U (Uᴴ * Q),← Matrix.mul_assoc U Uᴴ,hL,Matrix.mul_assoc,hR,hQ]

end Holant.Pauli.Route
