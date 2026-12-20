import Holant.ResidueIntrinsicDetector
import Holant.ResidueIntrinsicOrbits

/-! Linear actions of a distinguished letter and of a complementary word. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}


abbrev EndAt (D : I → Type) (k : Type) (i : I) := Matrix (D i) (D i) k

def single (j : I) (A : EndAt D k j) : ∀ i,EndAt D k i :=
  Function.update (fun i => (1 : EndAt D k i)) j A

omit [Fintype I] [(i : I) → Fintype (D i)] in
@[simp] theorem single_here (A : EndAt D k j) : single j A j = A :=
  Function.update_self _ _ _

omit [Fintype I] [(i : I) → Fintype (D i)] in
theorem single_else (A : EndAt D k j) {i : I} (off : i ≠ j) : single j A i = 1 :=
  Function.update_of_ne off _ _

omit [(i : I) → Fintype (D i)] in
theorem single_apply (A : EndAt D k j) (a b : ∀ i,D i) :
    Weyl.kron (single j A) a b = A (a j) (b j) *
      ∏ i ∈ Finset.univ.erase j,(1 : EndAt D k i) (a i) (b i) := by
  simp only [Weyl.kron,Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),single_here]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [single_else A (Finset.mem_erase.mp hi).1]

def letter (j : I) : EndAt D k j →ₗ[k] Matrix (∀ i,D i) (∀ i,D i) k where
  toFun A := Weyl.kron (single j A)
  map_add' A B := by ext a b; simp only [single_apply,Matrix.add_apply,add_mul]
  map_smul' c A := by ext a b; simp only [single_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,
    RingHom.id_apply]

def act (x : (∀ i,D i) → k) (j : I) : EndAt D k j →ₗ[k] ((∀ i,D i) → k) where
  toFun A := letter j A *ᵥ x
  map_add' A B := by rw [map_add,Matrix.add_mulVec]
  map_smul' c A := by rw [map_smul,Matrix.smul_mulVec]; rfl

def together (x : (∀ i,D i) → k) (j : I) : EndAt D k j →ₗ[k]
    Matrix (∀ i,D i) (∀ i,D i) k →ₗ[k] ((∀ i,D i) → k) where
  toFun A :=
    { toFun := fun B => (letter j A * B) *ᵥ x
      map_add' := by intros; rw [Matrix.mul_add,Matrix.add_mulVec]
      map_smul' := by intros; rw [Matrix.mul_smul,Matrix.smul_mulVec]; rfl }
  map_add' A B := by
    apply LinearMap.ext
    intro Z
    change (letter j (A + B) * Z) *ᵥ x = (letter j A * Z) *ᵥ x + (letter j B * Z) *ᵥ x
    rw [map_add,Matrix.add_mul,Matrix.add_mulVec]
  map_smul' c A := by
    apply LinearMap.ext
    intro Z
    change (letter j (c • A) * Z) *ᵥ x = c • ((letter j A * Z) *ᵥ x)
    rw [map_smul,Matrix.smul_mul,Matrix.smul_mulVec]

end Holant.Oracle.Chart.Intrinsic
