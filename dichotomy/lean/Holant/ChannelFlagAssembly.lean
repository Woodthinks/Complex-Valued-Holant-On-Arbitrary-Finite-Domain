import Holant.ChannelFlagLabels
import Holant.ChannelFlagCoordinate

/-!
# Reassembling all physical blocks on an edge

The position frames assemble as a block diagonal. The direct sum
labels are arbitrary, including spectators and empty sets of labels.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Sum

open Matrix Finset Link
open scoped Classical

variable {K D B : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B] {X : B → Type}
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)]
    (e : (Σ b, X b) ≃ D)

abbrev Ops (K : Type) (X : B → Type) := ∀ b, Matrix (X b) (X b) K
abbrev Frames (K : Type) [Field K] (X : B → Type)
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] :=
  ∀ b, (Matrix (X b) (X b) K)ˣ

def slot (b : B) : X b ↪ D where
  toFun x := e ⟨b,x⟩
  inj' _ _ h := by simpa using e.injective h

def glue (A : Ops K X) : Matrix D D K :=
  (blockDiagonal' A).submatrix e.symm e.symm

def sumFrame (a : Frames K X) : (Matrix D D K)ˣ where
  val := glue e (fun b => (a b).val)
  inv := glue e (fun b => (a b).inv)
  val_inv := by
    simp only [glue,submatrix_mul_equiv,← blockDiagonal'_mul]
    rw [show (fun b => (a b).val * (a b).inv) = 1 from
      funext fun b => (a b).val_inv,blockDiagonal'_one,submatrix_one _ e.symm.injective]
  inv_val := by
    simp only [glue,submatrix_mul_equiv,← blockDiagonal'_mul]
    rw [show (fun b => (a b).inv * (a b).val) = 1 from
      funext fun b => (a b).inv_val,blockDiagonal'_one,submatrix_one _ e.symm.injective]

def levels (z : ∀ b, X b → ℝ) (x : D) := z (e.symm x).1 (e.symm x).2

omit [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] in
theorem level_slot (z : ∀ b, X b → ℝ) (b : B) (i : X b) :
    levels e z (slot e b i) = z b i := by
  change levels e z (e ⟨b,i⟩) = _
  exact congrArg (fun x : Σ b, X b => z x.1 x.2) (e.symm_apply_apply ⟨b,i⟩)

omit [Fintype D] [DecidableEq D] [Fintype B]
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] in
theorem same (A : Ops K X) (b : B) (i j : X b) :
    glue e A (slot e b i) (slot e b j) = A b i j := by
  change glue e A (e ⟨b,i⟩) (e ⟨b,j⟩) = _
  simp [glue]

omit [Fintype D] [DecidableEq D] [Fintype B]
    [∀ b, Fintype (X b)] [∀ b, DecidableEq (X b)] in
theorem diff (A : Ops K X) {b c : B} (h : b ≠ c) (i : X b) (j : X c) :
    glue e A (slot e b i) (slot e c j) = 0 := by
  change glue e A (e ⟨b,i⟩) (e ⟨c,j⟩) = _
  simp only [glue,submatrix_apply,Equiv.symm_apply_apply,blockDiagonal'_apply_ne _ _ _ h]

omit [Fintype B] [∀ b, DecidableEq (X b)] in
theorem glue_inc (A : Ops K X) (b : B) :
    glue e A * inc K (slot e b) = inc K (slot e b) * A b := by
  ext i j
  obtain ⟨⟨c,x⟩,rfl⟩ := e.surjective i
  rw [mul_inc]
  by_cases h : c = b
  · subst c
    exact (same e A b x j).trans (inc_at _ _ _ _).symm
  rw [inc_out]
  · exact diff e A h x j
  rintro ⟨y,hy⟩
  exact h (congrArg Sigma.fst (e.injective hy.symm))

omit [Fintype B] [∀ b, DecidableEq (X b)] in
theorem inc_glue (A : Ops K X) (b : B) :
    (inc K (slot e b))ᵀ * glue e A = A b * (inc K (slot e b))ᵀ := by
  have h := congrArg Matrix.transpose (glue_inc e (fun c => (A c)ᵀ) b)
  simp only [transpose_mul,transpose_transpose] at h
  have he : (glue e (fun c => (A c)ᵀ))ᵀ = glue e A := by
    ext i j
    obtain ⟨⟨c,x⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨d,y⟩,rfl⟩ := e.surjective j
    change glue e (fun t => (A t)ᵀ) (slot e d y) (slot e c x) = glue e A (slot e c x) (slot e d y)
    by_cases ht : c = d
    · subst d; rw [same,same]; rfl
    rw [diff e _ (Ne.symm ht),diff e _ ht]
  rwa [he] at h


end Sum
end Controlled
end Holant.Channel.Filtration