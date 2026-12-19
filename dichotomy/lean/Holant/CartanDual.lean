import Holant.CartanMetric
import Holant.ClassicalMirror

/-! Reversal of the weighted real metric at opposite ends of an edge. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Conditional
open Channel Matrix Change Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y : Type} {R : Set (Op X)} {T : Set (Op Y)}
    {ρ : Op X} {η : Op Y} {e : X ≃ Y}

structure Link (R : Set (Op X)) (T : Set (Op Y)) (ρ : Op X) (η : Op Y)
    (e : X ≃ Y) : Prop where
  gates : ∀ M, mirror e M ∈ T ↔ M ∈ R
  state : mirror e ρ = η

theorem Link.back (h : Link R T ρ η e) : Link T R η ρ e.symm where
  gates M := by rw [← h.gates,show mirror e (mirror e.symm M) = M from mirror_back e.symm _]
  state := by rw [← h.state,mirror_back]

def mirrorLinear (e : X ≃ Y) : Op X →ₗ[ℂ] Op Y where
  toFun := mirror e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype X] [Fintype Y]

theorem mirror_mul (e : X ≃ Y) (A B : Op X) :
    mirror e (A * B) = mirror e B * mirror e A := by
  rw [mirror,mirror,mirror,Matrix.transpose_mul,Matrix.submatrix_mul_equiv]

theorem mirror_br (e : X ≃ Y) (A B : Op X) :
    mirror e (br A B) = br (mirror e B) (mirror e A) := by
  change mirrorLinear e (Complex.I • (A * B - B * A)) = _
  rw [map_smul,map_sub]
  change Complex.I • (mirror e (A * B) - mirror e (B * A)) = _
  rw [mirror_mul,mirror_mul]; rfl

theorem mirror_trace (e : X ≃ Y) (A : Op X) : trace (mirror e A) = trace A := by
  exact e.symm.sum_comp (fun i => A i i)

variable [DecidableEq X] [DecidableEq Y]

theorem Link.transfer (h : Link R T ρ η e) {M : Op X} (hm : M ∈ symmetries R ρ) :
    mirror e M ∈ symmetries T η := by
  have hu : mirrorLinear e 1 = 1 := by
    ext i j
    change mirror e (1 : Op X) i j = _
    simp [mirror,Matrix.one_apply]
  refine ⟨Mixing.tangent_linear (mirrorLinear e) ?_ hu hm.1,?_,?_⟩
  · exact fun N hn => Interpolation.subset_cone _ ⟨_,(h.gates N).mpr hn,rfl⟩
  · exact hm.2.1.transpose.submatrix _
  rw [← h.state,Commute,SemiconjBy,← mirror_mul,← mirror_mul,hm.2.2.eq]

def Link.swap (h : Link R T ρ η e) : symmetries R ρ ≃ₗ[ℝ] symmetries T η where
  toFun x := ⟨mirror e x,h.transfer x.property⟩
  invFun y := ⟨mirror e.symm y,h.back.transfer y.property⟩
  left_inv _ := Subtype.ext (mirror_back _ _)
  right_inv _ := Subtype.ext (mirror_back e.symm _)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem Link.trace (h : Link R T ρ η e)
    (A : symmetries R ρ) (B : symmetries T η) :
    Matrix.trace ((h.swap A).val * B.val * η) = Matrix.trace (A.val * (h.swap.symm B).val * ρ) := by
  have he (x z : Op X) (hz : Commute z ρ) :
      Matrix.trace (mirror e x * mirror e z * η) = Matrix.trace (x * z * ρ) := by
    rw [← h.state,← mirror_mul,← mirror_mul,mirror_trace,← Matrix.mul_assoc,hz.symm.eq,
      Matrix.trace_mul_comm,Matrix.mul_assoc]
  have hm := he A.val (mirror e.symm B.val) (h.back.transfer B.property).2.2
  rw [show mirror e (mirror e.symm B.val) = B.val from mirror_back e.symm _] at hm
  exact hm

end Holant.Pauli.Conditional
