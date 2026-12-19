import Holant.ScalarDual
import Holant.ScalarAverage

/-! The regular lift turns simultaneous unary factorization into a
single equation on the base. The positive-end potential remains in
the given subspace of toral directions. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
variable {B Ω Ω' T : Type} [Fintype B]
namespace Network
variable {P : Network L A} {n : T → Cell A → ℕ}
variable {R : Type} [AddCommGroup R] [Fintype Ω]
namespace Cover
variable (F : P.Cover n B Ω)

def aggregate (u : ∀ e : Ω × E, L e.2 → R) (e : E) (j : L e) :=
  ∑ q, u (q,e) j

omit [∀ e,Fintype (L e)] in
theorem average (u : ∀ e : Ω × E, L e.2 → R) (t : T) :
    ∑ b, F.charge u t b =
      pairing (P.pull false (aggregate u)) (Incidence.integral (n t)) := by
  rw [P.pull_pair,F.sum_charge]
  simp only [Incidence.integral,natCast_zsmul,aggregate]

omit [Fintype Ω] [Fintype B] [Fintype E] [∀ e,Fintype (L e)] in
theorem pair_sub (f g : Cell A → R) (m : Cell A → ℤ) :
    pairing (f - g) m = pairing f m - pairing g m := by
  simp [pairing,smul_sub,sum_sub_distrib]

omit [Fintype V] [Fintype B] [Fintype E] [∀ v,Fintype (A v)] [∀ e,Fintype (L e)] in
private theorem sum_in {J : Type} (g : Ω → J → ℝ) {Z : Submodule ℝ (J → ℝ)}
    (h : ∀ q, g q ∈ Z) : (fun j => ∑ q, g q j) ∈ Z := by
  have b : ∑ q,g q ∈ Z := Z.sum_mem (fun q _ => h q)
  have e : (fun j => ∑ q,g q j) = ∑ q,g q := by
    funext j
    rw [Finset.sum_apply]
  rw [e]
  exact b

omit [∀ e,Fintype (L e)] in
theorem balance [Nonempty Ω] {f : Cell A → ℝ} {d : ℕ} (hd : 0 < d)
    {U : ∀ e, Submodule ℝ (L e → ℝ)} (u : ∀ e : Ω × E, L e.2 → ℝ)
    (hu : ∀ e, u e ∈ U e.2)
    (h : ∀ t b, d • F.cost f t b = F.charge u t b) :
    ∃ z : ∀ e,L e → ℝ, (∀ e,z e ∈ U e) ∧
      ∀ t, pairing (f - P.pull false z) (Incidence.integral (n t)) = 0 := by
  let a := d * Fintype.card Ω
  have ha : (a:ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_pos hd Fintype.card_pos).ne'
  let z := fun e => (a:ℝ)⁻¹ • aggregate u e
  refine ⟨z,fun e => ?_,fun t => ?_⟩
  · apply Submodule.smul_mem
    exact sum_in (J := L e) (fun q => u (q,e)) (fun q => hu (q,e))
  have e := sum_congr (s₁ := univ) rfl (fun b _ => h t b)
  rw [← smul_sum,F.sum_cost,smul_smul,F.average] at e
  change a • pairing f (Incidence.integral (n t)) = _ at e
  rw [nsmul_eq_mul,P.pull_pair] at e
  rw [pair_sub,P.pull_pair,sub_eq_zero]
  refine Eq.trans (inv_mul_cancel_left₀ ha _).symm ?_
  rw [e]
  simp only [z,Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Cover
end Network
end Holant.PhaseFlow
