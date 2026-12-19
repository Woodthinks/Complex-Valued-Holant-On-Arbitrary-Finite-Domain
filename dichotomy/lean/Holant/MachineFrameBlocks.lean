import Holant.MachineFrame
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Intertwiners of matrix factors

Every coefficient block intertwines the two compressed slice families.
A block of the forward map times any block of the reverse map therefore
centralizes the original family. A scalar commutant suffices, even
without an explicit spanning set in the machine's input.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Frame
open scoped Kronecker
variable {A B T k : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field k]

def Full (W : T → Matrix A A k) : Prop :=
  ∀ M : Matrix A A k, (∀ t, W t * M = M * W t) → ∃ c : k, M = c • (1 : Matrix A A k)

theorem full [Nonempty A] {W : T → Matrix A A k}
    (h : Submodule.span k (Set.range W) = ⊤) : Full W := by
  intro M g
  have e (N : Matrix A A k) : N * M = M * N := by
    have hN : N ∈ Submodule.span k (Set.range W) := h.symm ▸ Submodule.mem_top
    induction hN using Submodule.span_induction with
    | mem x hx => obtain ⟨t,rfl⟩ := hx; exact g t
    | zero => rw [zero_mul,mul_zero]
    | add x y _ _ hx hy => rw [add_mul,mul_add,hx,hy]
    | smul c x _ hx => rw [Matrix.smul_mul,Matrix.mul_smul,hx]
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨M a a,Matrix.ext fun i j => ?_⟩
  have r := congrArg (fun N : Matrix A A k => N a j) (e (Matrix.single a i 1))
  rw [Matrix.single_mul_apply_same,one_mul] at r
  by_cases u : j = i
  · subst j
    rw [Matrix.mul_single_apply_same,mul_one] at r
    simpa using r
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ u] at r
    simpa [Matrix.one_apply,Ne.symm u] using r

def block (S : Matrix (A × B) (A × B) k) (b c : B) : Matrix A A k :=
  Matrix.of fun i j => S (i,b) (j,c)

omit [DecidableEq A] [Fintype A] [Fintype B] [DecidableEq B] in
theorem tensor_block (X : Matrix A A k) (Y : Matrix B B k) (b c : B) :
    block (X ⊗ₖ Y) b c = Y b c • X := by
  ext i j
  simp [block,mul_comm]

omit [DecidableEq A] [DecidableEq B] in
theorem block_mul (S R : Matrix (A × B) (A × B) k) (b c : B) :
    block (S * R) b c = ∑ d, block S b d * block R d c := by
  ext i j
  simp only [block,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply]
  exact Finset.sum_comm

omit [DecidableEq A] in
theorem intertwine (S : Matrix (A × B) (A × B) k)
    (X Y : Matrix A A k) (h : (X ⊗ₖ (1 : Matrix B B k)) * S = S * (Y ⊗ₖ (1 : Matrix B B k)))
    (b c : B) : X * block S b c = block S b c * Y := by
  have v := congrArg (fun N => block N b c) h
  simpa [block_mul,tensor_block,Matrix.one_apply,ite_smul] using v

variable {S R : Matrix (A × B) (A × B) k}

theorem central {W W' : T → Matrix A A k} (h : Full W)
    (s : ∀ t, (W t ⊗ₖ (1 : Matrix B B k)) * S = S * (W' t ⊗ₖ (1 : Matrix B B k)))
    (r : ∀ t, (W' t ⊗ₖ (1 : Matrix B B k)) * R = R * (W t ⊗ₖ (1 : Matrix B B k)))
    (b c d e : B) : ∃ z : k, block S b c * block R d e = z • (1 : Matrix A A k) := by
  apply h
  intro t
  rw [← Matrix.mul_assoc,intertwine S _ _ (s t),Matrix.mul_assoc,
    intertwine R _ _ (r t),Matrix.mul_assoc]

theorem block_pivot [Nonempty A] [Nonempty B] (h : S * R = 1) :
    ∃ b c, block S b c * block R c b ≠ 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  by_contra! hzero
  have g := block_mul S R b b
  rw [h,Finset.sum_eq_zero (fun c _ => hzero b c)] at g
  have t := congrArg (fun N : Matrix A A k => N a a) g
  simp [block] at t

end Holant.Oracle.Chart.Frame
