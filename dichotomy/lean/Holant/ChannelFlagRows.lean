import Holant.LinearProgram
import Holant.ChannelDiscrete

/-!
# Homogeneous rational systems

Rows are integer linear forms. An unrestricted real variable splits into
two nonnegative columns, and every inequality has a slack column. A
rational functional followed by one common rescaling preserves all strict
inequalities of any feasible real point.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Poly

open Finset Oracle

variable {I J R : Type} [Fintype I]

abbrev Row (I : Type) := I → ℤ

def eval [CommRing R] (a : Row I) (x : I → R) := ∑ i, (a i : R)*x i

section Eval
variable [CommRing R] (x : I → R)

omit [Fintype I] in
def atom [DecidableEq I] (i : I) : Row I := fun j => if j = i then 1 else 0

@[simp] theorem eval_atom [DecidableEq I] (i : I) : eval (atom i) x = x i := by
  simp [eval,atom]

@[simp] theorem eval_zero : eval (0 : Row I) x = 0 := by simp [eval]

@[simp] theorem eval_add (u v : Row I) : eval (u+v) x = eval u x + eval v x := by
  simp [eval,add_mul,sum_add_distrib]

@[simp] theorem eval_sub (u v : Row I) : eval (u-v) x = eval u x - eval v x := by
  simp [eval,sub_mul,sum_sub_distrib]

@[simp] theorem eval_neg (u : Row I) : eval (-u) x = -eval u x := by
  simp [eval,sum_neg_distrib]

@[simp] theorem eval_sum (s : Finset J) (u : J → Row I) :
    eval (∑ j ∈ s, u j) x = ∑ j ∈ s, eval (u j) x := by
  simp only [eval,Finset.sum_apply,Int.cast_sum,sum_mul]
  rw [Finset.sum_comm]

theorem eval_scale (u : Row I) (a : R) :
    eval u (fun i => a*x i) = a*eval u x := by
  rw [eval,eval,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Eval

theorem eval_func (u : Row I) (L : ℝ →ₗ[ℚ] ℚ) (x : I → ℝ) :
    eval u (L ∘ x) = L (eval u x) := by
  rw [eval,eval,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul]
  rfl

theorem eval_cast (u : Row I) (x : I → ℚ) :
    eval u (fun i => (x i : ℝ)) = (eval (R := ℚ) u x : ℝ) := by simp [eval]

def Feasible [CommRing R] [PartialOrder R] (a : J → Row I) (x : I → R) :=
  ∀ j, 0 ≤ eval (a j) x

variable [Fintype J] {a : J → Row I}

theorem rational {x : I → ℝ} (h : Feasible a x) :
    ∃ y : I → ℚ, Feasible a y ∧ ∀ j, 0 < eval (a j) x → 0 < eval (a j) y := by
  obtain ⟨L,hl⟩ := Mixing.rational_positive (fun j => eval (a j) x)
  refine ⟨L ∘ x,fun j => ?_,fun j hj => ?_⟩
  · rw [eval_func]
    rcases (h j).eq_or_lt with e|e
    · rw [← e,map_zero]
    · exact (hl j e).le
  · rw [eval_func]
    exact hl j hj

theorem shrink {M : Type} [Fintype M] (x : M → ℚ) (h : ∀ i, 0 ≤ x i) :
    ∃ k : ℚ, 0 < k ∧ ∀ i, 0 ≤ k * x i ∧ k * x i ≤ 1 := by
  let u := 1 + ∑ i, x i
  have hu : 0 < u := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => h i)
  refine ⟨u⁻¹,inv_pos.mpr hu,fun i => ⟨mul_nonneg (inv_pos.mpr hu).le (h i),?_⟩⟩
  rw [inv_mul_le_iff₀ hu,mul_one]
  exact (single_le_sum (f := x) (fun i _ => h i) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

abbrev Columns (I J : Type) := I ⊕ I ⊕ J

variable [DecidableEq J]

def augment (a : J → Row I) (j : J) : Row (Columns I J) :=
  Sum.elim (a j) (Sum.elim (-a j) (-(atom j)))

def decode [CommRing R] (u : Columns I J → R) (i : I) := u (.inl i) - u (.inr (.inl i))

def slack (j : J) : Columns I J := .inr (.inr j)

theorem augment_eq [CommRing R] (u : Columns I J → R) (j : J) :
    eval (augment a j) u = eval (a j) (decode u) - u (slack j) := by
  unfold eval
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [augment,Sum.elim_inr,Sum.elim_inl,decode,mul_sub,sum_sub_distrib]
  change _ + (eval (-(a j)) (fun i => u (.inr (.inl i))) +
    eval (-(atom j)) (fun i => u (.inr (.inr i)))) = _
  rw [eval_neg,eval_neg,eval_atom]
  unfold eval slack
  ring

def raw (a : J → Row I) (x : I → ℚ) : Columns I J → ℚ :=
  Sum.elim (fun i => max (x i) 0)
    (Sum.elim (fun i => max (-x i) 0) (fun j => eval (a j) x))

omit [Fintype J] [DecidableEq J] in
theorem raw_decode (x : I → ℚ) : decode (raw a x) = x := by
  funext i
  change max (x i) 0 - max (-x i) 0 = x i
  rcases le_total (x i) 0 with hi|hi
  · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi),zero_sub,neg_neg]
  · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi),sub_zero]

theorem augment_exists {x : I → ℚ} (h : Feasible a x) :
    ∃ u : Columns I J → ℚ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∀ j, eval (augment a j) u = 0) ∧ ∀ j, 0 < eval (a j) x → 0 < u (slack j) := by
  have hn : ∀ i, 0 ≤ raw a x i := by
    rintro (i|i|j)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact h j
  obtain ⟨k,hk,e⟩ := shrink _ hn
  refine ⟨fun i => k * raw a x i,e,fun j => ?_,fun _ h => mul_pos hk h⟩
  rw [eval_scale,augment_eq,raw_decode]
  change k * (eval (a j) x - eval (a j) x) = 0
  rw [sub_self,mul_zero]

end Holant.Channel.Filtration.Poly
