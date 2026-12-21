import Framework.TwoChoices
import Framework.ReplaceLabels

/-! A registered background gate has vanishing discrepancy. A two-term gate can be replaced by one of two registered words whenever its expansion makes a unique choice. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots Matrix
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

def base (i : I) : (B → D) → ℂ := S.word fun _ => i
def high (B : Type) [Fintype B] : (B → D) → ℂ :=
  base (S := S) a.u + base (S := S) a.v

def quiet (f : (B → D) → ℂ) : Prop :=
  ∀ x y, S.read x f ≠ 0 → S.read y f ≠ 0 → a.diff x y=0

omit [DecidableEq D] in
theorem pure (x : B → I) : a.quiet (S.word x) := by
  intro y z p q
  simp [S.delta] at p q
  simp [diff,p,q,cost_equal]

omit [DecidableEq I] in
theorem cap {x : Fin 2 → I}
    (p : S.read x (fun z => if z 0=z 1 then 1 else (0:ℂ)) ≠ 0) :
    x 1=S.τ (x 0) := by
  have h : S.read x (fun z => if z 0=z 1 then 1 else (0:ℂ)) =
      (S.w (x 0))⁻¹ * (S.w (x 1))⁻¹ * (S.Uᵀ * S.U) (S.τ (x 0)) (S.τ (x 1)) := by
    rw [read_apply,← (finTwoArrowEquiv D).symm.sum_comp,Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two,Matrix.mul_apply,Matrix.transpose_apply,V,Matrix.of_apply,
      mul_ite,mul_one,mul_zero]
    simp [Finset.mul_sum,mul_mul_mul_comm]
  rw [h] at p
  exact S.inv.injective ((S.rule _ _).mp (right_ne_zero_of_mul p))

theorem wire : a.quiet (fun z : Fin 2 → D => if z 0=z 1 then (1:ℂ) else 0) := by
  intro x y p q
  rw [diff,Fin.sum_univ_two,cap p,cap q,opposite,add_neg_cancel]

omit [DecidableEq D] in
theorem high_support (x : B → I) :
    S.read x (a.high B) ≠ 0 ↔ x=(fun _ => a.u) ∨ x=(fun _ => a.v) := by
  simp only [high,base,map_add,S.delta]
  split_ifs <;> norm_num <;> tauto

omit [DecidableEq D] in
theorem possibilities (x y : B → I) (p : S.read x (a.high B) ≠ 0)
    (q : S.read y (a.high B) ≠ 0) :
    a.diff x y=0 ∨ a.diff x y=Fintype.card B := by
  rcases (a.high_support _).mp p with rfl|rfl <;>
    rcases (a.high_support _).mp q with rfl|rfl <;>
    simp [diff,cost,a.ne,a.ne.symm,a.away.symm]

omit [DecidableEq D] in
theorem decided (x y : B → I) (p : S.read x (a.high B) ≠ 0)
    (q : S.read y (a.high B) ≠ 0) (z : a.diff x y=0) (t : a.diff y x=0) : x=y := by
  cases isEmpty_or_nonempty B
  · exact Subsingleton.elim _ _
  have c := Fintype.card_pos (α := B)
  rcases (a.high_support _).mp p with rfl|rfl <;>
    rcases (a.high_support _).mp q with rfl|rfl
  · rfl
  · simp [diff,cost] at z
  · simp [diff,cost] at t
  rfl

end Holant.Framework.Late.Axis
