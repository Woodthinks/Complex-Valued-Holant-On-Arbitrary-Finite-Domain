import Holant.ChannelFlagChange
import Holant.ChannelFlagSaturatedRotation
import Holant.ChannelFlagQRStep

/-! Paired diagonal phases on the two incidences of each physical edge. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Matrix Finset Holant.Channel Holant.Channel.Saturation
open scoped Classical

variable {C D W : Type} {I : W → Type} [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]

def angleDiagonal (z : D → ℝ) : (Matrix D D ℂ)ˣ where
  val := Matrix.diagonal (fun x => angleUnit (z x))
  inv := Matrix.diagonal (fun x => angleUnit (-z x))
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,← angle_add,add_neg_cancel]
      simp [angleUnit]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,← angle_add,neg_add_cancel]
      simp [angleUnit]
    · rw [Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

abbrev angleGauge (z : C → D → ℝ) : Group ℂ C D := fun c => angleDiagonal (z c)

theorem angleDiagonal_adjoint (z : D → ℝ) : (angleDiagonal z).valᴴ = (angleDiagonal z).inv := by
  rw [show (angleDiagonal z).val = Matrix.diagonal (fun x => angleUnit (z x)) from rfl,
    Matrix.diagonal_conjTranspose]
  exact congrArg Matrix.diagonal (funext fun x => star_angle (z x))

theorem angleGauge_respects (p : C → D → D) (z : C → D → ℝ) : Respects p (angleGauge z) := by
  intro c
  constructor <;> intro i j e <;> by_cases h : i = j
  · rw [h]
  · exact (e (Matrix.diagonal_apply_ne _ h)).elim
  · rw [h]
  · exact (e (Matrix.diagonal_apply_ne _ h)).elim

theorem angleGauge_mul_unitary (z : C → D → ℝ) (g : Group ℂ C D)
    (hg : ∀ c,Triangular.dot (g c) = 1) (c : C) : Triangular.dot ((angleGauge z * g) c) = 1 := by
  change ((angleDiagonal (z c)).val * (g c).val) * ((angleDiagonal (z c)).val * (g c).val)ᴴ = 1
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (g c).val,
    show (g c).val * (g c).valᴴ = 1 from hg c,Matrix.one_mul,angleDiagonal_adjoint,Units.val_inv]

theorem angleDiagonal_conjugates (z : D → ℝ) (u : (Matrix D D ℂ)ˣ)
    (E : Matrix D D ℂ) (f : D → ℂ) (h : u.val * E * u.inv = Matrix.diagonal f) :
    (angleDiagonal z * u).val * E * (angleDiagonal z * u).inv = Matrix.diagonal f := by
  let q := angleDiagonal z
  change (q.val * u.val) * E * (u.inv * q.inv) = _
  have hc : q.val * Matrix.diagonal f = Matrix.diagonal f * q.val := by
    change Matrix.diagonal _ * Matrix.diagonal f = Matrix.diagonal f * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm (angleUnit (z i)) (f i))
  calc
    _ = (q.val * (u.val * E * u.inv)) * q.inv := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal f := by rw [h,hc,Matrix.mul_assoc,q.val_inv,Matrix.mul_one]

def angleExponent (pin : (Σ v,I v) ≃ C × Bool) (z : C → D → ℝ) (v : W) (x : I v → D) : ℝ :=
  ∑ i, let q := pin ⟨v,i⟩; if q.2 then -z q.1 (x i) else z q.1 (x i)

theorem angleGauge_act (pin : (Σ v,I v) ≃ C × Bool) (z : C → D → ℝ)
    (f : Input ℂ D I) (v : W) (x : I v → D) :
    Many.Local.act pin (angleGauge z) f v x = angleUnit (angleExponent pin z v x) * f v x := by
  unfold Many.Local.act
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x),angleExponent,angle_sum]
  · apply congrArg (· * f v x)
    refine Finset.prod_congr rfl fun i _ => ?_
    let q := pin ⟨v,i⟩
    change (if q.2 then (angleDiagonal (z q.1)).inv (x i) (x i)
      else (angleDiagonal (z q.1)).val (x i) (x i)) =
      angleUnit (if q.2 then -z q.1 (x i) else z q.1 (x i))
    cases q.2
    · exact Matrix.diagonal_apply_eq (fun x => angleUnit (z q.1 x)) _
    · exact Matrix.diagonal_apply_eq (fun x => angleUnit (-z q.1 x)) _
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    apply mul_eq_zero_of_left
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    let q := pin ⟨v,i⟩
    change (if q.2 then (angleDiagonal (z q.1)).inv (y i) (x i)
      else (angleDiagonal (z q.1)).val (x i) (y i)) = 0
    cases q.2
    · exact Matrix.diagonal_apply_ne _ hi.symm
    · exact Matrix.diagonal_apply_ne _ hi

end Holant.Channel.Filtration.Physical
