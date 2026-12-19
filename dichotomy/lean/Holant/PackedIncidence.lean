import Holant.ChannelFlagPacked
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Flattening a packed tensor at a single incidence. A paired change
acts invertibly on both sides of each flattening. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Packed
open Matrix Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

abbrev Rest (a : C × Bool) (D : Type) := {b : C × Bool // b ≠ a} → D

def cut (a : C × Bool) : Word C D ≃ D × Rest a D where
  toFun x := (x a, fun b => x b)
  invFun p b := if h : b = a then p.1 else p.2 ⟨b,h⟩
  left_inv x := by
    funext b
    dsimp only
    split
    · next h => rw [h]
    · rfl
  right_inv p := by
    refine Prod.ext (dite_eq_left rfl) ?_
    funext b
    exact dite_eq_right b.property

def flatten (a : C × Bool) (f : Tensor K C D) : Matrix D (Rest a D) K :=
  Matrix.of fun i x => f ((cut a).symm (i,x))

def endMatrix (g : Physical.Group K C D) (a : C × Bool) : Matrix D D K :=
  Matrix.of fun i j => Fiber.entry (g a.1) a.2 i j

omit [Fintype C] [DecidableEq C] in
theorem endMatrix_one (a : C × Bool) : endMatrix (K := K) (D := D) 1 a = 1 := by
  ext i j
  rcases a with ⟨_, b⟩
  cases b <;> simp [endMatrix, Fiber.entry, Matrix.one_apply, eq_comm]

omit [Fintype C] [DecidableEq C] in
theorem endMatrix_mul (g h : Physical.Group K C D) (a : C × Bool) :
    endMatrix (g*h) a = endMatrix g a * endMatrix h a := by
  ext i j
  exact entry_mul (g a.1) (h a.1) a.2 i j

def restMatrix (a : C × Bool) (g : Physical.Group K C D) : Matrix (Rest a D) (Rest a D) K :=
  Matrix.of fun x y => ∏ i : {b : C × Bool // b ≠ a}, Fiber.entry (g i.val.1) i.val.2 (x i) (y i)

private theorem kernel_cut (a : C × Bool) (g : Physical.Group K C D)
    (i j : D) (x y : Rest a D) :
    kernel g ((cut a).symm (i,x)) ((cut a).symm (j,y)) = endMatrix g a i j * restMatrix a g x y := by
  let z (b : C × Bool) := Fiber.entry (g b.1) b.2 ((cut a).symm (i,x) b) ((cut a).symm (j,y) b)
  change (∏ b, z b) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (· = a) z]
  let b₀ : {b : C × Bool // b = a} := ⟨a,rfl⟩
  have h₀ : @Finset.univ _ (Subtype.fintype (fun b : C × Bool => b = a)) = {b₀} := by
    ext b
    exact iff_of_true (@Finset.mem_univ _ (Subtype.fintype (fun j : C × Bool => j = a)) b)
      (Finset.mem_singleton.mpr (Subtype.ext b.property))
  rw [h₀, Finset.prod_singleton]
  congr 1
  · simp [b₀,z,cut,endMatrix]
  · exact Finset.prod_congr rfl fun b _ => by simp [z,cut,b.property]

/-- The flattening uses the incidence action on its rows and the tensor
product of the actions at all other incidences on its columns. -/
theorem flatten_act (a : C × Bool) (g : Physical.Group K C D) (f : Tensor K C D) :
    flatten a (act g f) = endMatrix g a * flatten a f * (restMatrix a g)ᵀ := by
  ext i x
  simp only [flatten, Matrix.of_apply, act]
  rw [← (cut a).symm.sum_comp, Fintype.sum_prod_type]
  simp only [kernel_cut, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

theorem flatten_rank_act (a : C × Bool) (g : Physical.Group K C D) (f : Tensor K C D) :
    (flatten a (act g f)).rank = (flatten a f).rank := by
  have le (g : Physical.Group K C D) (f : Tensor K C D) :
      (flatten a (act g f)).rank ≤ (flatten a f).rank := by
    rw [flatten_act]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine (le g f).antisymm ?_
  simpa only [← act_mul, inv_mul_cancel, act_one] using le g⁻¹ (act g f)

theorem flatten_pull (a : C × Bool) (g : Physical.Group K C D) (f : Tensor K C D) :
    endMatrix g a * flatten a f = flatten a (act g f) * (restMatrix a g⁻¹)ᵀ := by
  have he := flatten_act a g⁻¹ (act g f)
  rw [← act_mul, inv_mul_cancel, act_one] at he
  conv_lhs => rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← endMatrix_mul,
    mul_inv_cancel, endMatrix_one, Matrix.one_mul]

end Holant.Channel.Filtration.Packed
