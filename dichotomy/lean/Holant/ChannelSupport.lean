import Holant.PlacementTurn
import Holant.ChannelExpandTrace

/-!
# The two active support projections of a joint return

Positive integer powers of one physical marginal suffice, even when the
physical marginal is singular. The input wire sees a transposed projection.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix Interpolation Cook.Directed
open scoped Kronecker MatrixOrder ComplexOrder

variable {C D X Y Z L K : Type} {A : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}
variable {P : Placement C D X} {Q : Placement C D Y}

theorem allows_dual {M : Op X} (h : P.Allows S M) : P.dual.Allows S Mᵀ := by
  have he : P.dual.encode Mᵀ = P.encode M := by
    ext x y
    change M (P.basis (flip P.exit y x)) (P.basis (flip P.exit x y)) = _
    rw [P.exit_flip y x,P.exit_flip x y]
    rfl
  rwa [Placement.Allows,he]

theorem allows_right [Fintype X] {M : Op (X × Y)} (h : (P.pair Q).Allows S M) :
    Q.Allows S (right M) := by
  have e : Placement.Order (Q.pair P) (P.pair Q) (Equiv.prodComm Y X) :=
    ⟨fun _ => Equiv.sumComm _ _,fun _ _ => rfl⟩
  exact (e.move h).left

variable [Fintype X] [DecidableEq X]

theorem allows_powers {M N : Op X} (h : P.Allows S M) (hh : pack N ∈ hull (positivePowers M)) :
    P.Allows S N := by
  have t (n : ℕ) : P.Allows S (M ^ (n+1)) := by
    induction n with
    | zero => simpa only [zero_add,pow_one] using h
    | succ n ih => rw [pow_succ]; exact ih.mul h
  apply P.closed S
  apply hull_subset_cone
  refine hull_mono ?_ hh
  rintro _ ⟨n,rfl⟩
  exact ⟨_,t n,rfl⟩

variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L]
variable [Fintype K] {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}
variable {i : Matrix X Z ℂ} {j : Matrix Y L ℂ}

theorem Compression.first_hull (c : Compression V W i j) :
    pack (i * iᴴ) ∈ hull (positivePowers (sigma V)) := by
  have e := powerAt_hull (sigma_pos V) 0
  rw [powerAt_expand _ c.active.target.posSemidef c.first c.left_state,
    powerAt_zero c.active.target,expand,Matrix.mul_one] at e
  exact e

theorem Compression.first_allows (c : Compression V W i j)
    (h : (P.pair Q).Allows S (choi V)) : P.Allows S (i * iᴴ) := by
  refine allows_powers ?_ c.first_hull
  rw [sigma,← left_choi]
  exact h.left

theorem Compression.second_allows (c : Compression V W i j)
    (h : (P.pair Q).Allows S (choi V)) : Q.Allows S (j * jᴴ)ᵀ := by
  refine allows_powers ?_ (Register.transpose_hull c.adjoint.first_hull)
  rw [sigma,← right_choi,Matrix.transpose_transpose]
  exact allows_right h

end Holant.Channel
