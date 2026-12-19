import Holant.MachineWiringRegister

/-!
# The physical observable computed by a register frame

The full line table entry is an exact product of expectation values
on the physical slots. The normalization factors cancel locally.
Rescaling a line at one end by any nonzero scalar and its partner
by the reciprocal leaves this table unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open Matrix Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable portGroup

variable {k L : Type} [Field k] (R : Register k) {d b : ℕ}
  (N : R.Naming L d b)

abbrev Operators := ∀ a j, Matrix (Port R.p R.D a j) (Port R.p R.D a j) k

def observables (z : Label R.G R.B) : R.Operators := fun a j =>
  out R.p R.U R.V a j *
    (R.P (R.p ⟨a,j⟩).1).action (shift R.p z a j) (frequency R.p z a j) *
    into R.p R.U R.V a j

def sample (M : R.Operators) :=
  ∏ a, R.g a ⬝ᵥ (kron (M a) *ᵥ R.f a)

theorem local_observable (z : Label R.G R.B) (a : Fin R.v) :
    (R.pairings a).expectation (R.ket a) (R.dual a) (shift R.p z a) (frequency R.p z a) =
      R.g a ⬝ᵥ (kron (R.observables z a) *ᵥ R.f a) := by
  rw [← Characters.expect,dual,ket,transform,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  have eq : (R.pairings a).action (shift R.p z a) (frequency R.p z a) =
      kron (fun j => (R.P (R.p ⟨a,j⟩).1).action (shift R.p z a j) (frequency R.p z a j)) :=
    joint_action (G := Port R.p R.G a) (B := Port R.p R.B a)
      (fun j => R.P (R.p ⟨a,j⟩).1) _ _
  rw [eq,kron_mul,kron_mul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (R.live a),one_mul]
  rfl

theorem line [DecidableEq k] (z : Label R.G R.B) :
    (R.assemble N).line (N.encode z) = R.sample (R.observables z) := by
  refine ((R.assemble N).line_image z).trans ?_
  change lineEntry R.p R.pairings R.ket N.views z = _
  refine Finset.prod_congr rfl fun a _ => ?_
  have g := R.local_state a
  exact (Characters.readLine_correct _ _ (R.dual a) _ _ g.1 _ (N.cover a) g.2.1).trans
    (R.local_observable z a)

theorem cancel (u : Fin R.n → Bool → k) (h : ∀ e, u e true * u e false = 1) :
    (∏ a, ∏ j, u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2) = 1 := by
  have e := R.p.prod_comp (fun i => u i.1 i.2)
  rw [Fintype.prod_sigma,Fintype.prod_sigma] at e
  rw [e]
  exact Finset.prod_eq_one fun i _ => by rw [Fintype.prod_bool,h]

theorem sample_rescaled {M T : R.Operators} (u : Fin R.n → Bool → k)
    (h : ∀ e, u e true * u e false = 1)
    (s : ∀ a j, M a j = u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2 • T a j) :
    R.sample M = R.sample T := by
  have e (a : Fin R.v) : kron (M a) =
      (∏ j, u (R.p ⟨a,j⟩).1 (R.p ⟨a,j⟩).2) • kron (T a) := by
    ext i l
    simp only [kron,Matrix.of_apply,s,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  simp only [sample,e,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,
    Finset.prod_mul_distrib,R.cancel u h,one_mul]

end Holant.Quadratic.Mixed.WeylNetwork.Register
