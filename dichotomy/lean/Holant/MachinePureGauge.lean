import Holant.MachinePureDescent
import Holant.MachineWeylBasis

/-!
# Retained tensors in unrelated local bases

The ket and dual are transported contragrediently. The scalar used to
normalize a factor of the ket need not itself be an integral unit.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D J : I → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {P : ∀ i, J i → Matrix (D i × D i) (D i × D i) k}
  {f g : (∀ i, D i) → k}
  {U V : ∀ i, Matrix (D i) (D i) k}

def moved (U V : ∀ i, Matrix (D i) (D i) k)
    (P : ∀ i, J i → Matrix (D i × D i) (D i × D i) k) :=
  fun i j => Stack.action (U i) (V i) * P i j * Stack.action (V i) (U i)

theorem ProductTest.gauge (h : ProductTest P f g)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1) :
    ProductTest (moved U V P) (kron U *ᵥ f) (g ᵥ* kron V) := by
  intro M hm
  have eq : kron U * kron V = 1 := by rw [kron_mul]; simp only [uv,kron_one]
  apply Follows.chart _ _ eq
  rw [kron_mul,kron_mul]
  apply h
  intro i
  obtain ⟨j,e⟩ := hm i
  refine ⟨j,?_⟩
  have a := congrArg (fun x => Stack.action (V i) (U i) *ᵥ x) e
  simp only [moved,Matrix.mulVec_mulVec,← Matrix.mul_assoc,Stack.inv (vu i),
    Matrix.one_mul] at a
  rwa [flat_move,Matrix.mulVec_mulVec]

omit [∀ i, DecidableEq (D i)] in
theorem ProductTest.scale (h : ProductTest P f g) {a b : k} (e : b * a = 1) :
    ProductTest P (a • f) (b • g) := by
  intro M hm
  unfold Follows
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_smul,e,one_smul]
  intro nz
  exact (congrArg (a • ·) (h M hm nz)).trans (smul_comm _ _ _)

theorem norm_gauge (h : g ⬝ᵥ f = 1) {a b : k} (e : b * a = 1)
    (vu : ∀ i, V i * U i = 1) :
    (b • (g ᵥ* kron V)) ⬝ᵥ (a • (kron U *ᵥ f)) = 1 := by
  have z : kron V * kron U = 1 := by rw [kron_mul]; simp only [vu,kron_one]
  rw [smul_dotProduct,dotProduct_smul,smul_smul,e,one_smul,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,z,Matrix.one_mulVec,h]

end Holant.Oracle.Chart.Weyl
