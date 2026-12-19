import Holant.ChannelFlagFactor
import Holant.ChannelFlagTranslate

/-!
# Products of position operators

All positions may have different dimensions. Identity factors are
literal identity matrices, including the one-dimensional factors.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Axes

open Matrix Finset Link
open scoped Classical

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]

abbrev Word (X : I → Type) := ∀ i, X i
abbrev Ops (K : Type) (X : I → Type) := ∀ i, Matrix (X i) (X i) K
abbrev Changes (K : Type) [Field K] (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] :=
  ∀ i, (Matrix (X i) (X i) K)ˣ

def tensor (A : Ops K X) : Matrix (Word X) (Word X) K :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

def slot (i : I) (M : Matrix (X i) (X i) K) : Ops K X :=
  Function.update 1 i M

def axis (i : I) (M : Matrix (X i) (X i) K) := tensor (slot i M)

omit [∀ i, DecidableEq (X i)] in
theorem tensor_mul (A B : Ops K X) : tensor (A*B) = tensor A * tensor B := by
  ext x y
  simp only [tensor,Matrix.of_apply,Pi.mul_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (κ := X) (fun i j => A i (x i) j * B i j (y i))

omit [∀ i, Fintype (X i)] [DecidableEq I] in
theorem tensor_one : tensor (1 : Ops K X) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y; simp [tensor]
  rw [one_apply_ne h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ i)
  exact one_apply_ne hi

def together (q : Changes K X) : (Matrix (Word X) (Word X) K)ˣ where
  val := tensor (fun i => (q i).val)
  inv := tensor (fun i => (q i).inv)
  val_inv := by rw [← tensor_mul]; simp [Pi.mul_def]; exact tensor_one
  inv_val := by rw [← tensor_mul]; simp [Pi.mul_def]; exact tensor_one

omit [∀ i, Fintype (X i)] [DecidableEq I] in
theorem tensor_single (x y : Word X) :
    tensor (fun i => Matrix.single (x i) (y i) (1 : K)) = Matrix.single x y 1 := by
  classical
  ext a b
  by_cases he : x = a
  · subst a
    by_cases h : y = b
    · subst b; simp [tensor]
    simp only [Matrix.single,Matrix.of_apply,h,and_false,ite_false]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    simp [hi]
  simp only [Matrix.single,Matrix.of_apply,he,false_and,ite_false]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  apply prod_eq_zero (mem_univ i)
  simp [hi]

theorem tensor_conj (q : Changes K X) (x y : Word X) :
    tensor (fun i => conj (q i)⁻¹ (Matrix.single (x i) (y i) 1)) =
      conj (together q)⁻¹ (Matrix.single x y 1) := by
  let M := fun i => Matrix.single (x i) (y i) (1 : K)
  change tensor ((fun i => (q i).inv) * M * (fun i => (q i).val)) = _
  rw [tensor_mul,tensor_mul,show tensor M = Matrix.single x y 1 from tensor_single x y]
  rfl

def piece (A : Ops K X) (s : Finset I) : Ops K X :=
  fun i => if i ∈ s then A i else 1

omit [Fintype I] in
theorem piece_insert (A : Ops K X) {s : Finset I} {i : I} (hi : i ∉ s) :
    piece A (insert i s) = slot i (A i) * piece A s := by
  funext j
  by_cases he : j = i
  · subst j; simp [piece,slot,hi]
  simp [piece,slot,he]

set_option maxHeartbeats 600000 in
theorem lift_bounds (e : Word X ↪ D) (g : (Matrix D D K)ˣ) (w : D → ℝ)
    (h₀ : Down w w (conj g (extend e 1))) (A : Ops K X) (z : I → ℝ)
    (h : ∀ i, Bound w w (z i) (conj g (extend e (axis i (A i))))) :
    Bound w w (∑ i, z i) (conj g (extend e (tensor A))) := by
  have hs (s : Finset I) : Bound w w (∑ i ∈ s, z i)
      (conj g (extend e (tensor (piece A s)))) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty,show piece A ∅ = 1 from funext (fun i => by simp [piece]),tensor_one]
      exact bound_zero.mpr h₀
    | @insert i s hi ih =>
      rw [sum_insert hi,piece_insert A hi,tensor_mul,extend_mul,conj_mul]
      exact (h i).mul ih
  have h₁ := hs univ
  rw [show piece A univ = A from funext fun i => by simp [piece]] at h₁
  exact h₁


end Axes
end Controlled
end Holant.Channel.Filtration