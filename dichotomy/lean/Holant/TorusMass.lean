import Holant.TorusTilt
import Holant.WeightMean

/-! Squared amplitudes compute the metric of diagonal responses. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}


namespace Torus

variable (Q : ∀ i, Rot (K i)) (g : Config K → ℂ)

omit [∀ i, Nonempty (K i)] in
theorem turn_dot (f : Config K → ℂ) :
    star (turn Q g) ⬝ᵥ turn Q f = star g ⬝ᵥ f := by
  let A := kron fun i => (Q i).valᴴ
  change star (A *ᵥ g) ⬝ᵥ A *ᵥ f = _
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec]
  simp only [A,kron_star,kron_mul,Matrix.conjTranspose_conjTranspose,unitary_right,kron_one,
    Matrix.one_mulVec]

omit [∀ i, Nonempty (K i)] in
theorem mass_total (hn : NormOne g) : (∑ x, mass Q g x) = 1 := by
  apply Complex.ofReal_injective
  simp only [mass,Complex.ofReal_sum, Complex.ofReal_one,Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def]
  change star (turn Q g) ⬝ᵥ turn Q g = 1
  rw [turn_dot, dotProduct_comm]
  exact hn

theorem dot_mass (i j : I) (a : K i → ℝ) (b : K j → ℝ) :
    star (slot (one K i) (realRotate (Q i) a) g) ⬝ᵥ slot (one K j) (realRotate (Q j) b) g =
      ((∑ x, a (x i) * (mass Q g x * b (x j)) : ℝ) : ℂ) := by
  rw [← turn_dot Q,dotProduct,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Pi.star_apply,slot_amplitude,mass,Complex.ofReal_mul,star_mul,
    Complex.normSq_eq_conj_mul_self,Complex.star_def,Complex.conj_ofReal]
  ring

omit [∀ i, Nonempty (K i)] in
theorem marginal_mass (i : I) (a : K i) (u : Config K → ℝ) :
    Weight.marginal (fun x : Config K => x i) u a =
      ∑ x : Config K, (if x i = a then (1 : ℝ) else 0) * u x := by
  apply sum_congr rfl
  intro x _
  split <;> simp

end Torus
end Holant.Pauli.Change
