import Holant.ClassicalLiftAcross

/-!
# The two-copy test on a pure pair

Exchanging the exposed coordinates at both endpoints leaves two
copies of the same pure marginal fixed, independently of spectator
coordinates. The resulting reshuffling is the conjugation map.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Mixing

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D]

def shell (W : Matrix A C ℂ) : Op (A × C) :=
  vecMulVec (fun p => W p.1 p.2) (star (fun p => W p.1 p.2))

omit [Fintype A] [Fintype C] in
theorem network_shell (W : Matrix A C ℂ) :
    network (shell W) = paired W W := rfl

omit [Fintype A] [Fintype C] in
theorem shell_star (W : Matrix A C ℂ) : (shell W)ᴴ = shell W := by
  rw [shell,Matrix.conjTranspose_vecMulVec,star_star]

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

theorem swap_invariant (W : Matrix A C ℂ) :
    let T := padded B D (shell W)
    (T ⊗ₖ T) * exchangeBoth A B C D = (T ⊗ₖ T) := by
  dsimp only
  rw [exchange_flip]
  ext ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨e,f⟩,⟨g,h⟩⟩⟩ ⟨⟨⟨u,v⟩,⟨w,x⟩⟩,⟨⟨i,j⟩,⟨k,l⟩⟩⟩
  rw [mul_flip]
  change padded B D (shell W) ((a,b),(c,d)) ((i,v),(k,x)) *
    padded B D (shell W) ((e,f),(g,h)) ((u,j),(w,l)) =
    padded B D (shell W) ((a,b),(c,d)) ((u,v),(w,x)) *
    padded B D (shell W) ((e,f),(g,h)) ((i,j),(k,l))
  simp only [padded_apply,shell,Matrix.vecMulVec_apply,Pi.star_apply]
  ring

def localSwap (U : Matrix X (A × B) ℂ) :=
  expand (U ⊗ₖ U) (flipGate (swapLeft A B))

variable {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

theorem invariant (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (W : Matrix A C ℂ) :
    let T := expose U V (shell W)
    (T ⊗ₖ T) * across (localSwap U) (localSwap V) = (T ⊗ₖ T) := by
  dsimp only
  have e : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have h : ((U ⊗ₖ V) ⊗ₖ (U ⊗ₖ V))ᴴ * ((U ⊗ₖ V) ⊗ₖ (U ⊗ₖ V)) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,e,Matrix.one_kronecker_one]
  rw [expose,← expand_pair,localSwap,localSwap,across_expand,expand_mul h]
  exact congrArg _ (swap_invariant (B := B) (D := D) W)

omit [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq C] in
theorem exposed_star (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    (W : Matrix A C ℂ) : (expose U V (shell W))ᴴ = expose U V (shell W) := by
  have h : (padded B D (shell W))ᴴ = padded B D (shell W) := by
    rw [show padded B D (shell W) =
      (shell W ⊗ₖ (1 : Op (B × D))).submatrix (weave _ _ _ _) (weave _ _ _ _) from ?_,
      Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,shell_star,Matrix.conjTranspose_one]
    rw [← Matrix.one_kronecker_one]
    rfl
  rw [expose,Channel.expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,h,← Matrix.mul_assoc]

omit [Fintype X] [Fintype Y] in
theorem exposed_net (U : Matrix X (A × B) ℂ) (V : Matrix Y (C × D) ℂ)
    (W : Matrix A C ℂ) :
    network (expose U V (shell W)) = raw U * paired W W * (raw V)ᵀ := by
  rw [← network_shell]
  exact net U V _

end Slot.Hilbert

end Holant.Pauli

