import Holant.ChannelPowers
import Holant.ChannelPieces

/-!
# Recovering the orthogonal projection from the channel

The power limit E is in the hull of positive returns. The Hilbert--Schmidt
orthogonal projection onto its range is the support power of EE*. We compute
that projection in a state-adapted chart to retain the multiplicity factors.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter Topology Interpolation

variable [DecidableEq X]

def action (M : Op (X × X)) (B : Op X) : Op X := pack.symm (M *ᵥ pack B)

theorem action_matrixAt (T : Op X →ₗ[ℂ] Op X) (B : Op X) :
    action (matrixAt pack T) B = T B := by
  rw [action,matrixAt_apply,LinearEquiv.symm_apply_apply]

omit [DecidableEq X] in
theorem action_mul (M N : Op (X × X)) (B : Op X) :
    action (M * N) B = action M (action N B) := by
  rw [action,action,action,LinearEquiv.apply_symm_apply,Matrix.mulVec_mulVec]

theorem action_injective {M N : Op (X × X)} (h : ∀ B, action M B = action N B) : M = N := by
  apply Matrix.ext_of_mulVec_single
  intro p
  obtain ⟨B,he⟩ := pack.surjective (Pi.single p (1 : ℂ))
  rw [← he]
  exact pack.symm.injective (h B)

omit [DecidableEq X] in
theorem action_sum (M : K → Op (X × X)) (B : Op X) :
    action (∑ k, M k) B = ∑ k, action (M k) B := by
  ext i j
  change ((∑ k, M k) *ᵥ pack B) (i,j) = _
  rw [Matrix.sum_apply]
  change _ = ∑ k, (M k *ᵥ pack B) (i,j)
  simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq X] in
theorem action_smul (c : ℂ) (M : Op (X × X)) (B : Op X) :
    action (c • M) B = c • action M B := by
  rw [action, Matrix.smul_mulVec, map_smul, action]

omit [DecidableEq X] in
theorem pack_trace (A B : Op X) : star (pack A) ⬝ᵥ pack B = trace (Aᴴ * B) := by
  change star (fun p : X × X => A p.1 p.2) ⬝ᵥ (fun p : X × X => B p.1 p.2) = _
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply]
  exact Finset.sum_comm

def outer (A : Op X) := vecMulVec (pack A) (star (pack A))

omit [DecidableEq X] in
theorem action_outer (A B : Op X) : action (outer A) B = trace (Aᴴ * B) • A := by
  rw [action,outer,Matrix.vecMulVec_mulVec,pack_trace]
  ext i j
  change A i j * trace (Aᴴ * B) = trace (Aᴴ * B) * A i j
  exact mul_comm _ _

theorem matrixAt_powers (T : Op X →ₗ[ℂ] Op X) (n : ℕ) :
    matrixAt pack (T ^ n) = matrixAt pack T ^ n := by
  induction n with
  | zero =>
    apply action_injective
    intro B
    rw [action_matrixAt,pow_zero,pow_zero,action,Matrix.one_mulVec,LinearEquiv.symm_apply_apply]
    rfl
  | succ n ih =>
    apply action_injective
    intro B
    rw [action_matrixAt,pow_succ,pow_succ,action_mul,← ih,action_matrixAt,action_matrixAt]
    rfl

omit [DecidableEq X] in
theorem range_support {E P : Op X} (hp : Pᴴ = P) (hpe : P * E = E) (hep : E * P = P) :
    SupportOf (E * Eᴴ) P := by
  refine ⟨hp,by rw [← Matrix.mul_assoc,hpe],?_⟩
  intro B hb
  have hz : Eᴴ * B = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc E, hb, Matrix.mul_zero]
  have h := congrArg Matrix.conjTranspose hep
  rw [Matrix.conjTranspose_mul,hp] at h
  rw [← h, Matrix.mul_assoc,hz,Matrix.mul_zero]

variable [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem expectation_hull (h : Supported V) :
    pack (matrixAt pack (expectation h)) ∈ hull (positivePowers (matrixAt pack (linear V))) := by
  have hc : Tendsto (fun n : ℕ => pack (matrixAt pack (linear V ^ n))) atTop
      (𝓝 (pack (matrixAt pack (expectation h)))) := by
    simp only [← diagramMatrix_bend]
    apply tendsto_pi_nhds.mpr
    intro p
    exact tendsto_pi_nhds.mp (power_bend_tendsto h)
      (Cover.args p.1.1 p.1.2 p.2.2 p.2.1)
  apply (hull_closed _).mem_of_tendsto hc
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact subset_hull _ ⟨m,congrArg pack (matrixAt_powers (linear V) (m+1)).symm⟩

namespace Corners.Chart
variable {L : Labels} {A : SA X} {D : Op X} (C : Chart A D L)

/-- Dimension of the multiplicity space, recovered from one primitive trace. -/
def multiplicity (i : L.Index) := trace (C.P (L.anchor i))

theorem multiplicity_pos (i : L.Index) : 0 < C.multiplicity i := by
  have h := C.atom (L.anchor i)
  rw [multiplicity,h.trace_eq_rank]
  exact Nat.cast_pos.mpr (h.rank_pos h.ne_zero)

theorem atom_trace (i : L.Index) (a : L.Row i) : trace (C.P ⟨i,a⟩) = C.multiplicity i := by
  have he := C.leg ⟨i,a⟩
  rw [← he.target,Matrix.trace_mul_comm,he.source]
  rfl

def unweighted : Chart A 1 L where
  P := C.P
  W := C.W
  atom := C.atom
  commute _ := by rw [Matrix.one_mul, Matrix.mul_one]
  orth := C.orth
  total := C.total
  leg := C.leg
  cross := C.cross

def orthogonal : Op (X × X) :=
  ∑ i, ∑ a : L.Row i, ∑ b : L.Row i,
    (C.multiplicity i)⁻¹ • outer (C.unit i a b)

theorem orthogonal_positive : C.orthogonal.PosSemidef := by
  refine Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun a _ =>
    Matrix.posSemidef_sum _ fun b _ => ?_
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr (C.multiplicity_pos i).le)

theorem orthogonal_action (B : Op X) : action C.orthogonal B =
    ∑ i, ∑ a : L.Row i, ∑ b : L.Row i,
      (trace (C.unit i b a * B) / C.multiplicity i) • C.unit i a b := by
  simp only [orthogonal,action_sum,action_smul,action_outer,C.unit_star,smul_smul,
    div_eq_inv_mul]

theorem orthogonal_mem (B : Op X) : action C.orthogonal B ∈ A := by
  rw [C.orthogonal_action]
  exact A.sum_mem fun i _ => A.sum_mem fun a _ => A.sum_mem fun b _ =>
    A.smul_mem (C.unit_leg i a b).mem _

theorem orthogonal_fixed (B : Op X) (hb : B ∈ A) : action C.orthogonal B = B := by
  refine (C.orthogonal_action B).trans (Eq.trans ?_ (C.expansion B hb).symm)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  have he := C.unweighted.corner_trace Matrix.PosDef.one hb i a b
  simpa only [unweighted,unit,weight,Matrix.one_mul,C.atom_trace] using he.symm

variable {h : Supported V} (C : Chart (fixed h) (sigma V) L)

theorem orthogonal_support :
    SupportOf (matrixAt pack (expectation h) * (matrixAt pack (expectation h))ᴴ) C.orthogonal := by
  apply range_support C.orthogonal_positive.isHermitian.eq
  · apply action_injective
    intro B
    rw [action_mul,action_matrixAt]
    exact C.orthogonal_fixed _ (expectation_fixed h B)
  · apply action_injective
    intro B
    rw [action_mul,action_matrixAt]
    exact expectation_of_fixed h (C.orthogonal_mem B)

theorem orthogonal_hull :
    pack C.orthogonal ∈ hull
      (positivePowers (matrixAt pack (expectation h) * (matrixAt pack (expectation h))ᴴ)) :=
  C.orthogonal_support.mem_hull (Matrix.posSemidef_self_mul_conjTranspose _)

end Corners.Chart
end Holant.Channel