import Holant.PassageAllowed
import Holant.PassageDual
import Holant.ClassicalBranchTest

/-! Physical channels on a pair of active spaces can be reversed
or conjugated. Their normalized action is a partial isometry. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Passage
open Matrix Channel Cook.Directed Conditional
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {V : K → Matrix X Y ℂ} {W : L → Matrix Y Z ℂ}
    {C D B : Type} [Fintype C] [DecidableEq C] [Fintype D]
    [DecidableEq D] [Nonempty D] {base : Bundle C} {S : Set (Gate base D)}
    [Fintype B] [DecidableEq B]
    {P Q T : Placement C D B}
    {U : Matrix B X ℂ} {F : Matrix B Y ℂ} {G : Matrix B Z ℂ}

open Holant.Channel.Passage

omit [DecidableEq X] [DecidableEq Y] [Fintype B] [DecidableEq B]
  [DecidableEq D] [Nonempty D] in
theorem adjoint (h : Allowed S P Q U F V) : Allowed S Q P F U (adj V) := by
  have ht := allows_dual (show (P.pair Q.dual).Allows S _ from h)
  rw [Physical.dual_pair,double_dual] at ht
  have he : choi (embed F U (adj V)) =
      (choi (embed U F V))ᵀ.submatrix (Equiv.prodComm B B) (Equiv.prodComm B B) := by
    rw [← embed_adj]
    ext ⟨a,b⟩ ⟨c,d⟩
    rw [choi_adj]
    simp only [Matrix.submatrix_apply,Equiv.prodComm_apply,Matrix.transpose_apply,
      choi,Matrix.of_apply,star_sum,star_mul,star_star]
    rfl
  rw [Allowed,he]
  exact (swap Q P.dual).move ht

omit [DecidableEq X] [DecidableEq Y] [Fintype B] [DecidableEq B]
  [DecidableEq D] [Nonempty D] in
theorem conjugate (h : Allowed S P Q U F V) :
    Allowed S P.dual Q.dual (bar U) (bar F) (dual V) := by
  have he : embed (bar U) (bar F) (dual V) = dual (embed U F V) := by
    funext k
    rw [embed,dual,dual,embed,bar_mul,bar_mul,bar_adj]
  have ht := allows_dual (show (P.pair Q.dual).Allows S _ from h)
  rw [Physical.dual_pair] at ht
  rw [Allowed,he,choi_dual]
  exact ht

omit [Fintype X] [DecidableEq B] in
theorem bar_iso (h : Uᴴ * U = 1) : (bar U)ᴴ * bar U = 1 := by
  rw [← bar_adj,← bar_mul,h,bar,Matrix.conjTranspose_one,Matrix.transpose_one]

omit [DecidableEq B] [Nonempty D] in
theorem matched (H : Physical S) (h : Allowed S P Q U F V)
    (hu : Uᴴ * U = 1) (hf : Fᴴ * F = 1) (hn : trace (sigma V) = 1) :
    Matched (choi V) := by
  apply Center.pass_restrict hu (bar_iso hf) (choi_pos V)
  · rw [← left_trace,left_choi]
    exact hn
  rw [bar,expand_choi]
  exact H.positive P Q.dual h

theorem triple (h : Supported V) (hm : Matched (choi V)) (B : Op Y) :
    phi V (phi (adj V) (phi V B)) = phi V B := by
  rw [← S_eq]
  exact (idempotent_iff_range_fixed h).mp (projection_of_matched h hm) B

end Holant.Pauli.Passage
