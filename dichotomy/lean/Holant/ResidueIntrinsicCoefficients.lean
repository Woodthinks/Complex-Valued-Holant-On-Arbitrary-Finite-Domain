import Holant.ResidueIntrinsicRecovery
import Holant.ResidueIntrinsicZero
import Holant.MachinePureTransfer
import Holant.DescentPlace

/-! Transfer of proportional vectors to a residue field.  A scalar in
the fraction field need not be integral. Vanishing of every two by two
minor suffices whenever the pivot vector survives. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}

theorem residual_scale {Y : Type} (ν : Place K) {u v : Y → ν.A} (a : ℂ)
    (eq : ν.A.subtype ∘ u = a • (ν.A.subtype ∘ v)) (live : ν.reduce ∘ v ≠ 0) :
    ∃ c : K,ν.reduce ∘ u = c • (ν.reduce ∘ v) := by
  obtain ⟨j,hj⟩ : ∃ j,ν.reduce (v j) ≠ 0 := by
    by_contra! h
    exact live (funext h)
  refine ⟨ν.reduce (u j) / ν.reduce (v j),funext fun i => ?_⟩
  have minor : u i * v j = u j * v i := by
    apply ν.A.subtype_injective
    rw [map_mul,map_mul]
    have e (k : Y) : ν.A.subtype (u k) = a * ν.A.subtype (v k) := congrFun eq k
    rw [e i,e j]
    ac_rfl
  change ν.reduce (u i) = ν.reduce (u j) / ν.reduce (v j) * ν.reduce (v i)
  rw [div_mul_eq_mul_div,eq_div_iff hj,← map_mul,← map_mul,minor]

structure Coefficients (ν : Place K) (f : Config D → ℂ) (C : ∀ i,Op (D i)) where
  primal : Config D → ν.A
  dual : Config D → ν.A
  mass : ν.reduce (dual ⬝ᵥ primal) ≠ 0
  source : ∃ c : ℂ,ν.A.subtype ∘ primal = c • (Weyl.kron C *ᵥ f)
  pair : ∃ d : ℂ,∀ w : Config D → ℂ,
    (ν.A.subtype ∘ dual) ⬝ᵥ (Weyl.kron C *ᵥ w) = d * (star f ⬝ᵥ w)

namespace Coefficients
variable (R : Coefficients ν f C)

def x : Config D → K := ν.reduce ∘ R.primal
def y : Config D → K := (ν.reduce (R.dual ⬝ᵥ R.primal))⁻¹ • (ν.reduce ∘ R.dual)

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem normalized : R.y ⬝ᵥ R.x = 1 := by
  rw [y,x,smul_dotProduct,← Follows.read,smul_eq_mul,inv_mul_cancel₀ R.mass]

omit [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem live : R.x ≠ 0 := by
  intro e
  have bad := R.normalized
  rw [e,dotProduct_zero] at bad
  exact zero_ne_one bad

def word (M : ∀ i,EndAt D ν.A i) : Matrix (Config D) (Config D) ν.A :=
  Matrix.of fun z w => ∏ i,M i (z i) (w i)

omit [DecidableEq I] [(i : I) → Fintype (D i)] [∀ (i : I), Nonempty (D i)] [(i : I) → DecidableEq (D i)] in
theorem word_map (M : ∀ i,EndAt D ν.A i) {E : Type} [Field E] (p : ν.A →+* E) :
    (word M).map p = Weyl.kron (fun i => (M i).map p) := by
  ext
  simp [word,Weyl.kron]

end Coefficients

end Holant.Pauli.Change
