import Holant.MachineWiring

/-!
# Scalar value under a family of local Pauli frames

All common nonzero reference scalars stay outside the register
computation. This yields an exact equality for the physical scalar,
including the phase, without reconstructing an adjoint.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable
variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D G : Fin n → Type} {k : Type} [Field k] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
  [∀ e, Fintype (G e)]
  (U : ∀ e, Matrix (D e) (G e) k) (V : ∀ e, Matrix (G e) (D e) k)

omit [∀ e, Fintype (D e)] in
theorem closed (h : ∀ e, U e * V e = 1) (z : ∀ a, State p D a) :
    (∑ x : ∀ e, G e, ∏ a, kron (into p U V a) (read p x a) (z a)) =
      ∏ e, (1 : Matrix (D e) (D e) k) (ends p D z e true) (ends p D z e false) := by
  simp only [factor]
  conv_rhs => enter [2,e]; rw [← h e,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => mul_comm _ _

def transform (f : ∀ a, State p D a → k) (a : Fin v) :
    State p G a → k := kron (into p U V a) *ᵥ f a

theorem contraction (h : ∀ e, U e * V e = 1) (f : ∀ a, State p D a → k) :
    eval p (transform p U V f) = eval p f := by
  let w := fun z : ∀ a, State p D a => ∏ a, f a (z a)
  change (∑ x, ∏ a, (kron (into p U V a) *ᵥ f a) (read p x a)) =
    ∑ x, w (assign p x)
  simp only [Matrix.mulVec,dotProduct,Fintype.prod_sum,Finset.prod_mul_distrib]
  rw [Finset.sum_comm,← identify p w]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul,mul_comm,closed p U V h]
 
omit [∀ e, DecidableEq (D e)] in
theorem reference (f : ∀ a, State p D a → k) (s : Fin v → k) :
    eval p (fun a => s a • f a) = (∏ a, s a) * eval p f := by
  simp only [eval,term,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.mul_sum]

theorem with_reference (h : ∀ e, U e * V e = 1) (f : ∀ a, State p D a → k)
    (s : Fin v → k) (hs : ∀ a, s a ≠ 0) :
    (∏ a, s a) * eval p (transform p U V (fun a => (s a)⁻¹ • f a)) = eval p f := by
  rw [contraction p U V h,reference,← mul_assoc,← Finset.prod_mul_distrib]
  simp only [mul_inv_cancel₀ (hs _),Finset.prod_const_one,one_mul]

end Holant.Quadratic.Mixed.WeylNetwork
