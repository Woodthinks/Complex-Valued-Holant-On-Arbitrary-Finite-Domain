import Holant.ChannelFlagAxis

/-!
# The trace adjoint of an actual position algebra

The coordinate slice fixes all spectator values. Its choice is local
to the proof. A trace pairing against elementary matrix units defines
the readout map in all characteristics.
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

variable (e : Word X ↪ D) (t : Word X) (i : I)

def freeze : X i ↪ Word X where
  toFun a := Function.update t i a
  inj' a b h := by simpa using congrFun h i

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem within (a : X i) (j : I) (h : j ≠ i) : freeze t i a j = t j := by
  change Function.update t i a j = t j
  simp [h]

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem same (a : X i) : freeze t i a i = a := by
  change Function.update t i a i = a
  simp

omit [∀ i, Fintype (X i)] in
theorem axis_at (M : Matrix (X i) (X i) K) (x y : Word X)
    (he : ∀ j, j ≠ i → x j = y j) : axis i M x y = M (x i) (y i) := by
  change ∏ j, slot i M j (x j) (y j) = _
  rw [prod_eq_single_of_mem i (mem_univ i)]
  · simp [slot]
  exact fun j _ h => by simp [slot,h,he j h]

omit [∀ i, Fintype (X i)] in
theorem axis_away (M : Matrix (X i) (X i) K) (x y : Word X)
    (he : ¬∀ j, j ≠ i → x j = y j) : axis i M x y = 0 := by
  push Not at he
  obtain ⟨j,hj,hn⟩ := he
  apply prod_eq_zero (mem_univ j)
  simp [slot,hj,hn]

theorem axis_inc (M : Matrix (X i) (X i) K) :
    axis i M * inc K (freeze t i) = inc K (freeze t i) * M := by
  ext x b
  rw [mul_inc]
  by_cases h : x ∈ Set.range (freeze t i)
  · obtain ⟨a,rfl⟩ := h
    rw [inc_at,axis_at,same,same]
    exact fun j hj => (within t i a j hj).trans (within t i b j hj).symm
  rw [inc_out _ _ _ h]
  apply axis_away
  intro he
  apply h
  refine ⟨x i,funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact same _ _ _
  rw [he j hj,within t i _ j hj,within t i _ j hj]

theorem embed_inc (M : Matrix (X i) (X i) K) :
    extend e (axis i M) * inc K ((freeze t i).trans e) =
      inc K ((freeze t i).trans e) * M := by
  have h : inc K ((freeze t i).trans e) = inc K e * inc K (freeze t i) := by
    ext j a
    rw [mul_inc]
    rfl
  rw [h,extend,Matrix.mul_assoc _ (inc K e)ᵀ,← Matrix.mul_assoc (inc K e)ᵀ,
    inc_left,Matrix.one_mul,Matrix.mul_assoc,axis_inc,Matrix.mul_assoc]

theorem axis_sum (M : Matrix (X i) (X i) K) :
    axis i M = ∑ a, ∑ b, M a b • axis i (Matrix.single a b 1) := by
  ext x y
  by_cases he : ∀ j, j ≠ i → x j = y j
  · simp [Matrix.sum_apply,axis_at i _ x y he,Matrix.single,ite_and]
  simp [Matrix.sum_apply,axis_away i _ x y he]

def read (B : Matrix D D K) : Matrix (X i) (X i) K :=
  Matrix.of fun b a => trace (extend e (axis i (Matrix.single a b 1)) * B)

def factor (K : Type) [Field K] : Factor K D (X i) where
  place := (freeze t i).trans e
  embed M := extend e (axis i M)
  read := read e i
  acts := embed_inc e t i
  paired M B := by
    rw [axis_sum,extend]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
      trace_sum,trace_smul,smul_eq_mul]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,read,extend,Matrix.of_apply]


end Axes
end Controlled
end Holant.Channel.Filtration