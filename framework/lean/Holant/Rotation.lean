import Holant.Variation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-! Unitary and positive diagonal factors for the paired edge action. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]

abbrev M (D : Type) := Matrix D D ℂ
abbrev Rot (D : Type) [Fintype D] [DecidableEq D] := Matrix.unitaryGroup D ℂ

def directM (g : Gauge D) : M D := Matrix.of g.direct
def dualM (g : Gauge D) : M D := Matrix.of g.dual

theorem pair_matrix (g : Gauge D) : directM g * (dualM g)ᵀ = 1 := by
  ext i j
  exact g.pair' i j

theorem pair_matrix' (g : Gauge D) : (dualM g)ᵀ * directM g = 1 :=
  mul_eq_one_comm.mp g.pair_matrix

theorem direct_unit (g : Gauge D) : IsUnit (directM g) :=
  ⟨⟨g.directM, g.dualMᵀ, g.pair_matrix, g.pair_matrix'⟩, rfl⟩

theorem direct_inj : Function.Injective (directM (D := D)) := by
  intro g h e
  have e' : g.dualMᵀ = h.dualMᵀ := by
    calc
      g.dualMᵀ = g.dualMᵀ * (h.directM * h.dualMᵀ) := by rw [pair_matrix,mul_one]
      _ = h.dualMᵀ := by rw [← e, ← mul_assoc, pair_matrix', one_mul]
  have e'' := congrArg Matrix.transpose e'
  rw [transpose_transpose, transpose_transpose] at e''
  cases g
  cases h
  unfold directM at e
  unfold dualM at e''
  cases e
  cases e''
  rfl

theorem direct_compose (g h : Gauge D) : (g.compose h).directM = g.directM * h.directM := rfl

def reverse (g : Gauge D) : Gauge D where
  direct i j := g.dual j i
  dual i j := g.direct j i
  pair i j := by simpa only [mul_comm, eq_comm] using g.pair' j i
  pair' i j := by simpa only [mul_comm, eq_comm] using g.pair j i

theorem direct_identity : (identity (D := D)).directM = 1 := by
  ext i j
  rfl

@[simp] theorem compose_identity (g : Gauge D) : g.compose identity = g := by
  apply direct_inj
  rw [direct_compose, direct_identity, mul_one]

@[simp] theorem identity_compose (g : Gauge D) : compose identity g = g := by
  apply direct_inj
  rw [direct_compose, direct_identity, one_mul]

@[simp] theorem reverse_compose (g : Gauge D) : g.reverse.compose g = identity := by
  apply direct_inj
  rw [direct_compose, direct_identity]
  exact pair_matrix' _

@[simp] theorem compose_reverse (g : Gauge D) : g.compose g.reverse = identity := by
  apply direct_inj
  rw [direct_compose, direct_identity]
  exact pair_matrix _

theorem undo (g : Bool → Gauge D) (T : Four D) :
    act (fun a => (g a).reverse) (act g T) = T := by
  rw [act_compose]
  simp only [reverse_compose, act_identity]

theorem orthogonal_col (U : Rot D) (i j : D) :
    (∑ k, U k i * star (U k j)) = if i = j then 1 else 0 := by
  have h := congrArg (fun A : M D => A j i) (Matrix.mem_unitaryGroup_iff'.mp U.property)
  simpa only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, one_apply,
    mul_comm, eq_comm] using h

theorem orthogonal_row (U : Rot D) (i j : D) :
    (∑ k, U i k * star (U j k)) = if i = j then 1 else 0 := by
  exact congrArg (fun A : M D => A i j) (Matrix.mem_unitaryGroup_iff.mp U.property)

def unit (U : Rot D) : Gauge D where
  direct i j := U i j
  dual i j := star (U i j)
  pair := orthogonal_col U
  pair' := orthogonal_row U

@[simp] theorem direct_unitary (U : Rot D) : (unit U).directM = U.val := rfl

theorem unit_inv (U : Rot D) : unit U⁻¹ = (unit U).reverse := by
  apply direct_inj
  rfl

theorem unit_mul (U V : Rot D) : unit (U * V) = (unit U).compose (unit V) := by
  apply direct_inj
  rfl

def rotate (u : Bool → Rot D) := act (fun b => unit (u b))

theorem rotate_inv (u : Bool → Rot D) (T : Four D) : rotate (fun a => (u a)⁻¹) (rotate u T) = T := by
  simp only [rotate, unit_inv, undo]

theorem rotate_mul (u v : Bool → Rot D) (T : Four D) :
    rotate u (rotate v T) = rotate (fun a => u a * v a) T := by
  simp only [rotate, act_compose, unit_mul]

def stretch (s : D → ℝ) (hs : ∀ i, 0 < s i) : Gauge D where
  direct i j := if i = j then (s i : ℂ) else 0
  dual i j := if i = j then (s i : ℂ)⁻¹ else 0
  pair := by
    intro i j
    have h : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
    by_cases e : i = j
    · subst j
      simp [h]
    · simp [e, Ne.symm e]
  pair' := by
    intro i j
    have h : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs i).ne'
    by_cases e : i = j
    · subst j
      simp [h]
    · simp [e]

theorem direct_stretch (s : D → ℝ) (hs : ∀ i, 0 < s i) :
    (stretch s hs).directM = Matrix.diagonal (fun i => (s i : ℂ)) := by
  ext i j
  rw [diagonal_apply]
  rfl

end Holant.Gauge
