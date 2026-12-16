import Holant.RankLift

/-! Interpolation of a prescribed rank. The minimum is taken over the
original monoid, so the argument needs only one adjoining operation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem prescribed (R : Submonoid (Mat D)) (hs : Over K (R : Set (Mat D)))
    {P : Mat D} (hp : P * P = P) (hn : P ≠ 0)
    (hc : tab P ∈ cone (tab '' (R : Set (Mat D)))) :
    ∃ A ∈ R, Step (R : Set (Mat D)) A (A*P*A) ∧ Through P (A*P*A) ∧
      (A*P*A).rank = P.rank := by
  classical
  obtain ⟨p,he⟩ := some_entry hn
  have hex : ∃ n : ℕ, ∃ M ∈ R, Through P M ∧ M.rank = n :=
    ⟨_,1,R.one_mem,by rw [Through,corner_one hp]; exact isUnit_one,rfl⟩
  obtain ⟨A,ha,hu,hv⟩ := Nat.find_spec hex
  have hd := through_square hp hu
  refine ⟨A,ha,least_step K R hs hp he hc ha hu ?_,hd,le_antisymm ?_ (through_rank hp hd)⟩
  · intro M hm hf
    rw [hv]
    exact Nat.find_min' hex ⟨M,hm,hf,rfl⟩
  · exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Holant.Rank
