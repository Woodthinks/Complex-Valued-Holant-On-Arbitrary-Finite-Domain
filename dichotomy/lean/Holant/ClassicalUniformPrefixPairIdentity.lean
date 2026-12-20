import Holant.ClassicalUniformPrefixPureProduct
import Holant.ClassicalUniformPrefixIndependent

/-! On attachment of the pure partner the old prefix contributes only
the identity to the communication space. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A]


variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem contraction_of_pure_pair (R : Op ((X × Y) × Z)) (hR : R.PosSemidef)
    (norm : trace (right (left R)) = 1) (pure : (skip R).rank = 1) (B : Op Z) :
    contraction R B = contraction (skip R) B ⊗ₖ right (left R) := by
  let e : (X × Z) × Y → (X × Y) × Z := fun p => ((p.1.1,p.2),p.1.2)
  let P := R.submatrix e e
  have first : left P = skip R := rfl
  have second : right P = right (left R) := by
    ext y y'
    simp [P,e,right,left,Fintype.sum_prod_type]
  have traceP : trace P = 1 := by rw [← right_trace,second,norm]
  have product := pure_left_product (hR.submatrix e) traceP (first.symm ▸ pure)
  change P = left P ⊗ₖ right P at product
  rw [first,second] at product
  ext ⟨x,y⟩ ⟨x',y'⟩
  simp only [contraction,Matrix.of_apply,Matrix.kronecker_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  have entry := congrFun (congrFun product ((x,p),y)) ((x',q),y')
  change R ((x,y),p) ((x',y'),q) = skip R (x,p) (x',q) * right (left R) y y' at entry
  rw [entry]
  ring

omit [DecidableEq Z] in
theorem communicating_pair_identity (R : Op ((X × Y) × Z)) (H : Op X) (G : Op Y)
    (P : Op ((X × X) × (Y × Y)))
    (hH : IsUnit H) (hG : IsUnit G) (communication : Communicates R H G P)
    (product : ∀ B,contraction R B = contraction (skip R) B ⊗ₖ (G*G)) :
    ∀ w ∈ LinearMap.range P.mulVecLin, ∀ x : X × X,
      ∃ c : ℂ, (fun y => w (x,y)) = c • flatten (1 : Op Y) := by
  intro w hw x
  let A : Op (X × Y) := fun p q => w ((p.1,q.1),(p.2,q.2))
  have vectorA : vector A = w := by funext p; rfl
  have inRange : vector A ∈ LinearMap.range P.mulVecLin := vectorA.symm ▸ hw
  obtain ⟨B,equation⟩ := (communication A).mp inRange
  rw [product B] at equation
  let Z₀ := H⁻¹ * contraction (skip R) B * H⁻¹
  have invRight : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have invLeft : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  have sandwich : H * Z₀ * H = contraction (skip R) B := by
    dsimp [Z₀]
    rw [← Matrix.mul_assoc H,← Matrix.mul_assoc H,invRight,Matrix.one_mul,Matrix.mul_assoc,invLeft,Matrix.mul_one]
  have target : (H ⊗ₖ G) * (Z₀ ⊗ₖ (1 : Op Y)) * (H ⊗ₖ G) =
      contraction (skip R) B ⊗ₖ (G*G) := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,sandwich]
  have unit := unit_filter H G hH hG
  have eqA : A = Z₀ ⊗ₖ (1 : Op Y) := by
    apply unit.mul_right_inj.mp
    apply unit.mul_left_inj.mp
    exact equation.trans target.symm
  refine ⟨Z₀ x.1 x.2,?_⟩
  funext ⟨y,y'⟩
  change A (x.1,y) (x.2,y') = _
  rw [eqA]
  rfl

end Holant.Pauli.Change
