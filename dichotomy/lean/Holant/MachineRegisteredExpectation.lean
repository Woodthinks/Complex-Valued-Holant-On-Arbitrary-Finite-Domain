import Holant.MachinePureTransfer
import Holant.DescentPlace

/-! Numerical and physical line values with different ket coordinates.
A normalized dual makes a nonzero eigenvalue unique. Consequently
the particular dual used by the register need not be transported
along the coordinate changes. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Quadratic.Follows
open Matrix
open scoped Classical

variable {K A B : Type} [Field K] [Fintype A] [Fintype B]
  {v w : A → K} {M : Matrix A A K} {x y : B → K} {N : Matrix B B K}

theorem value_of_eigen (norm : w ⬝ᵥ v = 1) {c : K} (eq : M *ᵥ v = c • v) :
    w ⬝ᵥ (M *ᵥ v) = c := by
  rw [eq,dotProduct_smul,norm,smul_eq_mul,mul_one]

theorem value_congr (h : Follows v w M) (k : Follows x y N)
    (norm : w ⬝ᵥ v = 1) (norm' : y ⬝ᵥ x = 1)
    (same : ∀ c : K,M *ᵥ v = c • v ↔ N *ᵥ x = c • x) :
    w ⬝ᵥ (M *ᵥ v) = y ⬝ᵥ (N *ᵥ x) := by
  by_cases a : w ⬝ᵥ (M *ᵥ v) = 0
  · by_cases b : y ⬝ᵥ (N *ᵥ x) = 0
    · exact a.trans b.symm
    · exact value_of_eigen norm ((same _).mpr (k b))
  · exact (value_of_eigen norm' ((same _).mp (h a))).symm

theorem eigen_change (U : Matrix B A K) (L : Matrix A B K)
    [DecidableEq A] (undo : L * U = 1)
    {a : K} (live : a ≠ 0) (move : x = a • (U *ᵥ v))
    (intertwine : N *ᵥ (U *ᵥ v) = U *ᵥ (M *ᵥ v)) (c : K) :
    M *ᵥ v = c • v ↔ N *ᵥ x = c • x := by
  rw [move,Matrix.mulVec_smul,intertwine,smul_comm c]
  constructor
  · intro eq
    rw [eq,Matrix.mulVec_smul]
  · intro eq
    have t := congrArg (fun q => L *ᵥ q) (smul_right_injective _ live eq)
    simpa only [Matrix.mulVec_smul,Matrix.mulVec_mulVec,← Matrix.mul_assoc,undo,Matrix.one_mul,Matrix.one_mulVec] using t

variable (ν : Descent.Place K) (f g : A → ν.A) (P : Matrix A A ν.A)

private theorem value_specialize (follow : Follows (ν.A.subtype ∘ f) (ν.A.subtype ∘ g)
    (P.map ν.A.subtype)) (norm : g ⬝ᵥ f = 1)
    (test : Follows x y N) (normalized : y ⬝ᵥ x = 1)
    (same : ∀ c : K,P.map ν.reduce *ᵥ (ν.reduce ∘ f) = c • (ν.reduce ∘ f) ↔
      N *ᵥ x = c • x) :
    ν.reduce (g ⬝ᵥ (P *ᵥ f)) = y ⬝ᵥ (N *ᵥ x) := by
  have h := specialize ν.A.subtype ν.A.subtype_injective ν.reduce P f g follow
  have good : (ν.reduce ∘ g) ⬝ᵥ (ν.reduce ∘ f) = 1 := by
    rw [← read,norm,map_one]
  rw [read,act]
  exact h.value_congr test good normalized same

private theorem value_nonzero_iff (follow : Follows (ν.A.subtype ∘ f) (ν.A.subtype ∘ g)
    (P.map ν.A.subtype))
    (live : P.map ν.reduce *ᵥ (ν.reduce ∘ f) ≠ 0) :
    ν.reduce (g ⬝ᵥ (P *ᵥ f)) ≠ 0 ↔
      ν.A.subtype (g ⬝ᵥ (P *ᵥ f)) ≠ 0 := by
  constructor
  · exact fun h z => h (by rw [ν.A.subtype_injective (z.trans (map_zero _).symm),map_zero])
  · intro h zero
    have eigen : P *ᵥ f = (g ⬝ᵥ (P *ᵥ f)) • f := by
      unfold Follows at follow
      rw [← act,← read] at follow
      funext i
      apply ν.A.subtype_injective
      simpa only [Pi.smul_apply,smul_eq_mul,map_mul,Function.comp_apply] using congrFun (follow h) i
    apply live
    rw [← act,eigen]
    funext i
    simp [zero]

theorem integral_expectation (mass : ν.reduce (g ⬝ᵥ f) ≠ 0)
    (follow : Follows (ν.A.subtype ∘ f)
      ((ν.A.subtype (g ⬝ᵥ f))⁻¹ • (ν.A.subtype ∘ g)) (P.map ν.A.subtype))
    (test : Follows x y N) (normalized : y ⬝ᵥ x = 1)
    (same : ∀ c : K,P.map ν.reduce *ᵥ (ν.reduce ∘ f) = c • (ν.reduce ∘ f) ↔
      N *ᵥ x = c • x)
    (live : N *ᵥ x ≠ 0) :
    ∃ z : ν.A,ν.A.subtype z = ν.A.subtype (g ⬝ᵥ (P *ᵥ f)) / ν.A.subtype (g ⬝ᵥ f) ∧
      ν.reduce z = y ⬝ᵥ (N *ᵥ x) ∧ (ν.reduce z ≠ 0 ↔ ν.A.subtype z ≠ 0) := by
  have unit : IsUnit (g ⬝ᵥ f) := by
    rw [ν.A.valuation_eq_one_iff]
    exact (ν.unit_iff _).mp mass
  let t := unit.unit
  have norm : (t.inv • g) ⬝ᵥ f = 1 := by
    rw [smul_dotProduct,smul_eq_mul]
    exact t.inv_val
  have inv : ν.A.subtype t.inv = (ν.A.subtype (g ⬝ᵥ f))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul,show t.inv * (g ⬝ᵥ f) = 1 from t.inv_val,map_one])
  have scale : ν.A.subtype ∘ (t.inv • g) =
      (ν.A.subtype (g ⬝ᵥ f))⁻¹ • (ν.A.subtype ∘ g) := by
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,inv]
  rw [← scale] at follow
  have nonzero : P.map ν.reduce *ᵥ (ν.reduce ∘ f) ≠ 0 := by
    intro zero
    exact live (by simpa only [zero_smul] using (same 0).mp (by rw [zero,zero_smul]))
  refine ⟨_,?_,value_specialize ν f _ P follow norm test normalized same,
    value_nonzero_iff ν f _ P follow nonzero⟩
  rw [smul_dotProduct,smul_eq_mul,map_mul,inv,div_eq_mul_inv,mul_comm]

end Holant.Quadratic.Follows
