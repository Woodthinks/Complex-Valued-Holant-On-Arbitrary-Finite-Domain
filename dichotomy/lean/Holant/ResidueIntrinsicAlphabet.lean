import Holant.ResidueIntrinsicEntry
import Holant.ResidueIntrinsicAction

/-! The residue alphabet has exactly the projective labels of its
complex source.  The auxiliary legal matrices are closed under products. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Matrix Channel Oracle.Chart Oracle.Chart.Intrinsic Quadratic Descent
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {ν : Place K} {f : Config D → ℂ} {C : ∀ i,Op (D i)}


namespace IntrinsicRow
variable {active : I → Prop} (E : ∀ i,Entry ν (C i) (active i))

theorem scalar_down {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    {F G : Op X} (right : F * G = 1) {M : Matrix X X ν.A} {P : Op X}
    (eq : M.map ν.A.subtype * F = F * P) (sc : Scalar P) :
    Scalar (M.map ν.reduce) := by
  obtain ⟨c,rfl⟩ := sc
  have gc : M.map ν.A.subtype = c • (1 : Op X) := by
    calc
      _ = M.map ν.A.subtype * F * G := by rw [Matrix.mul_assoc,right,Matrix.mul_one]
      _ = _ := by rw [eq,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,right]
  let i := Classical.choice (inferInstance : Nonempty X)
  have ig : M = M i i • (1 : Matrix X X ν.A) := by
    have d := congrArg (fun N : Op X => N i i) gc
    change ν.A.subtype (M i i) = (c • (1 : Op X)) i i at d
    rw [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at d
    apply Matrix.ext
    intro j k
    apply ν.A.subtype_injective
    change M.map ν.A.subtype j k = _
    rw [gc,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,d,
      Matrix.one_apply,Matrix.one_apply,apply_ite ν.A.subtype,map_one,map_zero]
  refine ⟨ν.reduce (M i i),?_⟩
  conv => lhs; rw [ig]
  ext j k
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    map_mul,Matrix.one_apply,Matrix.one_apply,apply_ite ν.reduce,map_one,map_zero]

def alphabet : Letters D (fun i => (E i).Tag) K active where
  id₀ := fun _ => 0
  U := fun i a => ((E i).U a).map ν.reduce
  V := fun i a => ((E i).V a).map ν.reduce
  unit := by intro i; rw [(E i).unit,Matrix.map_one _ (map_zero _) (map_one _)]
  reverseUnit := by intro i; rw [(E i).reverseUnit,Matrix.map_one _ (map_zero _) (map_one _)]
  inverse := by
    intro i a
    rw [← Matrix.map_mul,(E i).inverse,Matrix.map_one _ (map_zero _) (map_one _)]
  span := by
    intro i hi A
    simp only [Entry.U,dite_eq_left hi]
    exact ((E i).packet hi).span A
  distinct := by
    intro i hi a b hab
    simp only [Entry.V,Entry.U,dite_eq_left hi] at hab
    exact ((E i).packet hi).distinct a b hab
  legal := fun i => (E i).Legal
  identity := fun i => (E i).one
  forward := fun i _ => (E i).legal_U
  backward := fun i _ => (E i).legal_V
  multiply := fun i => (E i).multiply

end IntrinsicRow

end Holant.Pauli.Change
