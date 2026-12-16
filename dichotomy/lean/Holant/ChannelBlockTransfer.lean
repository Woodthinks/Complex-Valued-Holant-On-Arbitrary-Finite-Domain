import Holant.ChannelSwap

/-!
# Transfer on a whole central summand

The coordinate inclusion of one full central class is the concatenation of
the transported spectator frames. The compressed transfer is computed on
that entire class. Only the analysis of its entries uses a base atom.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


variable {I : Type} [Fintype I] [DecidableEq I]

def concatenate (A : I → Matrix X Z ℂ) : Matrix X (I × Z) ℂ :=
  Matrix.of fun x u => A u.1 x u.2

omit [Fintype X] [DecidableEq I] in
theorem concatenate_projection (A : I → Matrix X Z ℂ) :
    concatenate A * (concatenate A)ᴴ = ∑ i, A i * (A i)ᴴ := by
  ext x y
  simp only [concatenate,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.sum_apply]

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem concatenate_inner (A : I → Matrix X Z ℂ) (i j : I) (u v : Z) :
    ((concatenate A)ᴴ * concatenate A) (i,u) (j,v) = ((A i)ᴴ * A j) u v := rfl

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem concatenate_outer (A : I → Matrix X Z ℂ) (B : Op X) (i j : I) (u v : Z) :
    ((concatenate A)ᴴ * B * concatenate A) (i,u) (j,v) = ((A i)ᴴ * B * A j) u v := rfl

omit [Fintype X] in
theorem concatenate_single [DecidableEq Z] (A : I → Matrix X Z ℂ) (i j : I) (u v : Z) :
    concatenate A * Matrix.single (i,u) (j,v) (1 : ℂ) * (concatenate A)ᴴ =
      A i * Matrix.single u v (1 : ℂ) * (A j)ᴴ := by
  ext x y
  rw [Matrix.mul_apply,Matrix.mul_apply, Finset.sum_eq_single_of_mem (j,v) (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [Matrix.mul_single_apply_same, Matrix.mul_single_apply_same]
      rfl
    · intro z _ hz
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, zero_mul]
  · intro z _ hz
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, zero_mul]

namespace Corners.Chart

variable [DecidableEq X] [DecidableEq Y]
variable {V : K → Matrix X Y ℂ} {h : Supported V} {L : Labels} (C : Chart (fixed h) (sigma V) L)

def spectatorBasis (i : L.Index) := (C.chooseFibers h.target i).basis.columnsMatrix
abbrev Space (i : L.Index) := Fin (C.chooseFibers h.target i).dim

theorem spectator_iso (i : L.Index) : (C.spectatorBasis i)ᴴ * C.spectatorBasis i = 1 :=
  (C.chooseFibers h.target i).basis.isometry

theorem spectator_support (i : L.Index) :
    C.spectatorBasis i * (C.spectatorBasis i)ᴴ = C.P (L.anchor i) := by
  unfold spectatorBasis
  rw [Frame.projector,Fiber.support]

theorem spectator_left (i : L.Index) : C.P (L.anchor i) * C.spectatorBasis i = C.spectatorBasis i := by
  have he := congrArg (· * C.spectatorBasis i) (C.spectator_support i)
  rw [Matrix.mul_assoc,C.spectator_iso,Matrix.mul_one] at he
  exact he.symm

theorem spectator_right (i : L.Index) :
    (C.spectatorBasis i)ᴴ * C.P (L.anchor i) = (C.spectatorBasis i)ᴴ := by
  have he := congrArg Matrix.conjTranspose (C.spectator_left i)
  rw [Matrix.conjTranspose_mul,(C.atom _).herm] at he
  exact he

def piece (i : L.Index) (a : L.Row i) := C.W ⟨i,a⟩ * C.spectatorBasis i
def blockBasis (i : L.Index) := concatenate (C.piece i)

theorem leg_piece (i : L.Index) (a d : L.Row i) :
    (C.W ⟨i,a⟩)ᴴ * C.piece i d = if a = d then C.spectatorBasis i else 0 := by
  rw [piece,← Matrix.mul_assoc]
  split
  · subst d
    rw [(C.leg _).source]
    exact C.spectator_left i
  · rw [C.leg_orth _ _ (by simp [*]),Matrix.zero_mul]

theorem piece_leg (i : L.Index) (a d : L.Row i) :
    (C.piece i a)ᴴ * C.W ⟨i,d⟩ = if a = d then (C.spectatorBasis i)ᴴ else 0 := by
  have he := congrArg Matrix.conjTranspose (C.leg_piece i d a)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    apply_ite Matrix.conjTranspose,Matrix.conjTranspose_zero,eq_comm (a := d) (b := a)] using he

theorem piece_piece (i : L.Index) (a d : L.Row i) :
    (C.piece i a)ᴴ * C.piece i d =
      if a = d then (1 : Op (C.Space i)) else 0 := by
  conv => lhs; arg 2; rw [piece]
  rw [← Matrix.mul_assoc,C.piece_leg]
  split
  · exact C.spectator_iso i
  · exact Matrix.zero_mul _

theorem block_isometry (i : L.Index) : (C.blockBasis i)ᴴ * C.blockBasis i = 1 := by
  ext ⟨a,u⟩ ⟨d,v⟩
  rw [blockBasis,concatenate_inner,C.piece_piece]
  by_cases had : a = d <;> simp [had,Matrix.one_apply]

theorem block_space (i : L.Index) :
    C.blockBasis i * (C.blockBasis i)ᴴ = C.central i := by
  rw [blockBasis,concatenate_projection,central]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [piece,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (C.spectatorBasis i),
    C.spectator_support]
  have he : C.W ⟨i,a⟩ * C.P (L.anchor i) = C.W ⟨i,a⟩ := (C.leg _).right
  rw [he,(C.leg _).target]

def spectatorTransfer (i : L.Index) (n : ℕ) :=
  rearrange (restrictMap (C.spectatorBasis i) (linear V ^ n))

def blockTransfer (i : L.Index) (n : ℕ) :=
  rearrange (restrictMap (C.blockBasis i) (linear V ^ n))

theorem piece_single (i : L.Index) (a d : L.Row i) (u v : C.Space i) :
    C.blockBasis i * Matrix.single (a,u) (d,v) (1 : ℂ) * (C.blockBasis i)ᴴ =
      C.W ⟨i,a⟩ * (C.spectatorBasis i * Matrix.single u v (1 : ℂ) * (C.spectatorBasis i)ᴴ) *
        (C.W ⟨i,d⟩)ᴴ := by
  rw [blockBasis,concatenate_single]
  simp only [piece,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem block_swap (i : L.Index) (n : ℕ) :
    C.blockTransfer i n = swapExtend (L.Row i) (C.spectatorTransfer i n) := by
  ext ⟨⟨a,u⟩,⟨b,v⟩⟩ ⟨⟨c,w⟩,⟨d,t⟩⟩
  simp only [blockTransfer,spectatorTransfer,rearrange,swapExtend,Matrix.of_apply,restrictMap_apply,
    C.piece_single,linear_power]
  have hl : C.W ⟨i,d⟩ ∈ fixed h := (C.leg _).mem
  have hr : (C.W ⟨i,b⟩)ᴴ ∈ fixed h := star_mem (C.leg _).mem
  rw [power_right h hr,power_left h hl]
  rw [blockBasis,concatenate_outer]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.piece_leg,
    Matrix.mul_assoc _ (C.W ⟨i,b⟩)ᴴ,C.leg_piece]
  by_cases had : a = d <;> by_cases hbc : b = c <;> simp [had,hbc]

end Corners.Chart
end Holant.Channel