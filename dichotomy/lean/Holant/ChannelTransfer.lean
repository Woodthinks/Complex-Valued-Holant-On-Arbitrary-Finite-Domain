import Holant.ChannelPositive

/-!
# Rearrangement of a local transfer

The transfer has entries T(E_dc)_{ab} at ((a,c),(b,d)). In particular a
trace functional times the identity becomes a positive product when the
functional is faithful. Conversely, every unital map having product transfer
takes only scalar values.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Filter Topology
open scoped Kronecker

variable [DecidableEq X]

def rearrange (T : Op X →ₗ[ℂ] Op X) : Op (X × X) :=
  Matrix.of fun p q => T (Matrix.single q.2 p.2 1) p.1 q.1

omit [Fintype X] in
theorem rearrange_hermitian {T : Op X →ₗ[ℂ] Op X} (h : ∀ B, T Bᴴ = (T B)ᴴ) :
    (rearrange T).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨a,c⟩ ⟨b,d⟩
  change star (T (Matrix.single c d 1) b a) = T (Matrix.single d c 1) a b
  rw [← Matrix.conjTranspose_apply,← h,Matrix.conjTranspose_single,star_one]

theorem product_formula {T : Op X →ₗ[ℂ] Op X} {P Q : Op X}
    (hp : rearrange T = P ⊗ₖ Q) (B : Op X) : T B = trace (Q * B) • P := by
  have he (i j : X) : T (Matrix.single i j 1) = Q j i • P := by
    ext a b
    have he' := congrArg (fun R : Op (X × X) => R (a,j) (b,i)) hp
    change T (Matrix.single i j 1) a b = P a b * Q j i at he'
    rw [he', Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [Matrix.matrix_eq_sum_single B]
  simp only [map_sum,Matrix.mul_sum,Matrix.trace_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hes : Matrix.single i j (B i j) = B i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [hes,map_smul,he,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_mul_single]
  change B i j • Q j i • P = (B i j * (Q j i * 1)) • P
  rw [mul_one,smul_smul]

theorem scalar_of_product {T : Op X →ₗ[ℂ] Op X} (hu : T 1 = 1)
    (hp : ProductOperator (rearrange T)) (B : Op X) : ∃ z : ℂ, T B = z • (1 : Op X) := by
  obtain ⟨P,Q,he⟩ := hp
  have hq := (product_formula he 1).symm.trans hu
  rw [Matrix.mul_one] at hq
  by_cases hz : trace Q = 0
  · rw [hz,zero_smul] at hq
    have hB : B = 0 := by rw [← Matrix.one_mul B, ← hq,Matrix.zero_mul]
    exact ⟨0,by rw [hB,map_zero,zero_smul]⟩
  refine ⟨trace (Q * B) / trace Q,?_⟩
  rw [product_formula he B, ← hq,smul_smul,div_mul_cancel₀ _ hz]

/-- Compression of an operator on matrix space to one coordinate inclusion. -/
def restrictMap (A : Matrix X Y ℂ) (T : Op X →ₗ[ℂ] Op X) : Op Y →ₗ[ℂ] Op Y where
  toFun B := Aᴴ * T (A * B * Aᴴ) * A
  map_add' B C := by
    rw [Matrix.mul_add,Matrix.add_mul,map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' z B := by
    rw [Matrix.mul_smul,Matrix.smul_mul,map_smul,Matrix.mul_smul,Matrix.smul_mul]
    rfl

omit [DecidableEq X] in
theorem restrictMap_apply (A : Matrix X Y ℂ) (T : Op X →ₗ[ℂ] Op X) (B : Op Y) :
    restrictMap A T B = Aᴴ * T (A * B * Aᴴ) * A := rfl

omit [DecidableEq X] in
theorem restrictMap_star (A : Matrix X Y ℂ) {T : Op X →ₗ[ℂ] Op X}
    (ht : ∀ B, T Bᴴ = (T B)ᴴ) (B : Op Y) :
    restrictMap A T Bᴴ = (restrictMap A T B)ᴴ := by
  simp only [restrictMap_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← ht, Matrix.mul_assoc]

variable [DecidableEq Y] [DecidableEq Z] {V : K → Matrix X Y ℂ}

theorem restrictMap_one (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : A * Aᴴ ∈ fixed h) (n : ℕ) : restrictMap A (linear V ^ n) 1 = 1 := by
  have hp' : S V (A * Aᴴ) = A * Aᴴ := hp
  rw [restrictMap_apply,Matrix.mul_one,linear_power,Function.iterate_fixed hp',
    ← Matrix.mul_assoc,ha,Matrix.one_mul,ha]

theorem restrictMap_recover (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : A * Aᴴ ∈ fixed h) (n : ℕ) (B : Op X) :
    A * restrictMap A (linear V ^ n) (Aᴴ * B * A) * Aᴴ =
      (S V)^[n] (A * Aᴴ * B * (A * Aᴴ)) := by
  have hp' : A * Aᴴ * (A * Aᴴ) = A * Aᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc A Aᴴ A,ha,Matrix.mul_one]
  rw [restrictMap_apply,linear_power]
  have he : A * (Aᴴ * B * A) * Aᴴ = A * Aᴴ * B * (A * Aᴴ) := by simp only [Matrix.mul_assoc]
  rw [he, power_right h hp, power_left h hp]
  simp only [← Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc] at hp'
  rw [hp']
  simp only [Matrix.mul_assoc] at hp' ⊢
  rw [hp']

theorem power_stable (h : Supported V) (n : ℕ) {B : Op X}
    (hf : S V ((S V)^[n] B) = (S V)^[n] B) : S V (S V B) = S V B := by
  have he : (S V)^[n] (S V B - B) = 0 := by
    rw [← linear_power, map_sub, linear_power, linear_power, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply',hf,sub_self]
  have h0 := power_kernel h n he
  exact sub_eq_zero.mp ((applyK_sub (step V) (S V B) B).symm.trans h0)

theorem transient_nonproduct (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : A * Aᴴ ∈ fixed h) (B : Op X)
    (hb : A * Aᴴ * S V (S V B) * (A * Aᴴ) ≠ A * Aᴴ * S V B * (A * Aᴴ)) (n : ℕ) :
    ¬ProductOperator (rearrange (restrictMap A (linear V ^ n))) := by
  intro hg
  obtain ⟨z,hz⟩ := scalar_of_product (restrictMap_one h ha hp n) hg (Aᴴ * B * A)
  have hf : S V (A * Aᴴ) = A * Aᴴ := hp
  have he : S V ((S V)^[n] (A * Aᴴ * B * (A * Aᴴ))) = (S V)^[n] (A * Aᴴ * B * (A * Aᴴ)) := by
    rw [← restrictMap_recover h ha hp,hz,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
    exact (applyK_smul (step V) z _).trans (congrArg (z • ·) hf)
  have hs := power_stable h n he
  simp only [S_mul_right h hf,S_mul_left h hf] at hs
  exact hb hs

omit [DecidableEq Z] in
theorem restriction_limit (h : Supported V) (A : Matrix X Z ℂ) (B : Op Z) :
    Tendsto (fun n : ℕ => restrictMap A (linear V ^ n) B) atTop
      (𝓝 (restrictMap A (expectation h) B)) := by
  have hc : Continuous (fun P : Op X => Aᴴ * P * A) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  simp only [restrictMap_apply,linear_power]
  exact (hc.tendsto _).comp (powers_tendsto h (A * B * Aᴴ))

theorem rearrange_limit (h : Supported V) (A : Matrix X Z ℂ) :
    Tendsto (fun n : ℕ => rearrange (restrictMap A (linear V ^ n))) atTop
      (𝓝 (rearrange (restrictMap A (expectation h)))) := by
  exact tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr fun j =>
    ((continuous_id.matrix_elem i.1 j.1).tendsto _).comp
      (restriction_limit h A (Matrix.single j.2 i.2 1)))

theorem linear_power_star (V : K → Matrix X Y ℂ) (n : ℕ) (B : Op X) :
    (linear V ^ n) Bᴴ = ((linear V ^ n) B)ᴴ := by
  simp only [linear_power]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact applyK_star _ _

theorem rearrange_restriction_hermitian (V : K → Matrix X Y ℂ) (A : Matrix X Z ℂ) (n : ℕ) :
    (rearrange (restrictMap A (linear V ^ n))).IsHermitian :=
  rearrange_hermitian (restrictMap_star A (linear_power_star V n))

open Corners

def localState (V : K → Matrix X Y ℂ) (A : Matrix X Z ℂ) : Op Z :=
  (weight (sigma V) (A * Aᴴ))⁻¹ • (Aᴴ * sigma V * A)

theorem localState_pos (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : Atom (fixed h) (A * Aᴴ)) : (localState V A).PosDef := by
  have hi : Function.Injective A.mulVec := by
    intro u v he
    have he' := congrArg (fun w => Aᴴ *ᵥ w) he
    simpa only [Matrix.mulVec_mulVec,ha,Matrix.one_mulVec] using he'
  exact (h.target.conjTranspose_mul_mul_same hi).smul (inv_pos.mpr (weight_pos h.target hp))

theorem local_expectation (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : Atom (fixed h) (A * Aᴴ)) (B : Op Z) :
    restrictMap A (expectation h) B = trace (localState V A * B) • (1 : Op Z) := by
  let P := A * Aᴴ
  let D := A * B * Aᴴ
  have hf : S V P = P := hp.mem
  have he : P * D * P = D := by
    unfold P D
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul,← Matrix.mul_assoc Aᴴ A,ha,Matrix.one_mul]
  obtain ⟨c,hc⟩ := hp.scalar (show expectation h D ∈ fixed h from expectation_fixed h D)
  have hs : expectation h D = c • P := by
    have he' := congrArg (expectation h) he
    rw [expectation_mul_right h hf,expectation_mul_left h hf] at he'
    exact he'.symm.trans hc
  have hw : trace (Aᴴ * sigma V * A * B) = c * weight (sigma V) P := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ, Matrix.mul_assoc]
    change trace (sigma V * D) = _
    rw [← expectation_preserves h D, hs, Matrix.mul_smul, Matrix.trace_smul]
    rfl
  rw [restrictMap_apply, hs, Matrix.mul_smul, Matrix.smul_mul, localState,
    Matrix.smul_mul,Matrix.trace_smul,hw,smul_eq_mul,mul_comm c,
    inv_mul_cancel_left₀ (weight_pos h.target hp).ne']
  unfold P
  rw [← Matrix.mul_assoc,ha,Matrix.one_mul,ha]

theorem local_transfer_limit (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : Atom (fixed h) (A * Aᴴ)) :
    rearrange (restrictMap A (expectation h)) = (1 : Op Z) ⊗ₖ localState V A := by
  ext ⟨a,c⟩ ⟨b,d⟩
  simp only [rearrange,Matrix.of_apply,local_expectation h ha hp,Matrix.trace_mul_single,
    Matrix.smul_apply,Matrix.kronecker_apply]
  change (localState V A c d * 1) * (1 : Op Z) a b = (1 : Op Z) a b * localState V A c d
  rw [mul_one,mul_comm]

theorem local_transfer_positive (h : Supported V) {A : Matrix X Z ℂ} (ha : Aᴴ * A = 1)
    (hp : Atom (fixed h) (A * Aᴴ)) :
    ∀ᶠ n : ℕ in atTop, (rearrange (restrictMap A (linear V ^ n))).PosDef := by
  apply eventual_posDef (rearrange_limit h A) (rearrange_restriction_hermitian V A)
  rw [local_transfer_limit h ha hp]
  exact Matrix.PosDef.one.kronecker (localState_pos h ha hp)

end Holant.Channel