import Holant.TorusRational
import Holant.TorusTangents

/-! Simultaneous diagonal coordinates and their rational linear structure. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing Interpolation Finset
open scoped MatrixOrder ComplexOrder Classical
variable {X Y : Type} [Fintype X] [DecidableEq X] {S : Set (Op X)}
    {U : Rot X} {p : X → ℝ}

def readDiagonal (U : Rot X) : (X → ℝ) →ₗ[ℝ] Op X where
  toFun := realRotate U
  map_add' a b := by
    have e : (fun i => ((a + b) i : ℂ)) = (fun i => (a i : ℂ)) + fun i => (b i : ℂ) := by
      ext; simp
    unfold realRotate rotateDiagonal
    rw [e,← map_add,Matrix.diagonal_add]
    rfl
  map_smul' r a := by
    have e : (fun i => ((r • a) i : ℂ)) = (r : ℂ) • fun i => (a i : ℂ) := by
      ext; simp
    unfold realRotate
    rw [e,rotateDiagonal_smul,RingHom.id_apply,Complex.coe_smul]

theorem read_inj (U : Rot X) : Function.Injective (readDiagonal U) := by
  intro a b he
  ext i
  exact Complex.ofReal_injective (congrFun (rotateDiagonal_injective U he) i)

theorem read_one (U : Rot X) : realRotate U 1 = 1 := by
  unfold realRotate
  convert rotateDiagonal_one U using 2

theorem diagonal_commute (U : Rot X) (a b : X → ℝ) : Commute (realRotate U a) (realRotate U b) := by
  change realRotate U a * realRotate U b = realRotate U b * realRotate U a
  unfold realRotate
  rw [rotateDiagonal_mul,rotateDiagonal_mul,mul_comm]

def toral (S : Set (Op X)) (U : Rot X) : Submodule ℝ (X → ℝ) :=
  ((tangent S).restrictScalars ℝ).comap (readDiagonal U)

def prices (S : Set (Op X)) (U : Rot X) := Weight.rational (toral S U)

theorem real_prices (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (U : Rot X) :
    Weight.extend (prices S U) = toral S U :=
  Weight.rational_span _ fun _ ha => rational_tangent h1 hm ha

theorem const_toral (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (U : Rot X) (t : ℝ) :
    (fun _ => t) ∈ toral S U := by
  have ho : (1 : X → ℝ) ∈ toral S U := by
    change realRotate U 1 ∈ tangent S
    rw [read_one]
    exact tangent_one h1 hm
  simpa [Pi.smul_def] using (toral S U).smul_mem t ho

end Holant.Channel
