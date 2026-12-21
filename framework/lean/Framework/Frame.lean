import Framework.LeastRank

/-! Minimum-rank frames and the four possible orientations of their
interfaces. The maps through two frames are compressed, then lifted
back to the original states before the rank comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Holant.Interpolation
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]

structure Frame (S : Submonoid (Matrix D D ℂ)) (X Y : Matrix D R ℂ) : Prop where
  pair : Yᵀ * X = 1
  mem : X * Yᵀ ∈ S
  least : ∀ W ∈ S, W ≠ 0 → Fintype.card R ≤ W.rank

variable {S : Submonoid (Matrix D D ℂ)} {E W : Matrix D D ℂ}
variable {X Y V Z : Matrix D R ℂ} {C : Matrix R R ℂ}

theorem Minimum.frame (h : Minimum S E) :
    ∃ X Y : Matrix D (Fin E.rank) ℂ, Frame S X Y ∧ E=X*Yᵀ := by
  obtain ⟨X,Y,P,Q,e,p,q⟩ := Rank.factor E
  refine ⟨X,Y,⟨?_,e ▸ h.mem,fun W w n => by rw [Fintype.card_fin]; exact h.least _ w n⟩,e⟩
  have i := h.idempotent
  rw [e] at i
  have he := congrArg (fun A => P * A * Qᵀ) i
  have yq : Yᵀ * Qᵀ = 1 := by rw [← transpose_mul,q,transpose_one]
  rw [← Matrix.mul_assoc P,← Matrix.mul_assoc P,p,Matrix.one_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Yᵀ Qᵀ,yq,Matrix.mul_one] at he
  exact he

namespace Frame

theorem swap (f : Frame S X Y) (tr : ∀ M ∈ S, Mᵀ ∈ S) : Frame S Y X := by
  refine ⟨?_,?_,f.least⟩
  · simpa only [transpose_mul,transpose_transpose,transpose_one] using
      congrArg Matrix.transpose f.pair
  · simpa only [transpose_mul,transpose_transpose] using tr _ f.mem

theorem through (f : Frame S X Y) (g : Frame S V Z) (w : W ∈ S) :
    X * (Yᵀ*W*V) * Zᵀ ∈ S := by
  simpa only [Matrix.mul_assoc] using S.mul_mem (S.mul_mem f.mem w) g.mem

theorem recover (f : Frame S X Y) (g : Frame S V Z) (C : Matrix R R ℂ) :
    Yᵀ * (X*C*Zᵀ) * V = C := by
  rw [← Matrix.mul_assoc Yᵀ,← Matrix.mul_assoc Yᵀ,f.pair,Matrix.one_mul,
    Matrix.mul_assoc,g.pair,Matrix.mul_one]

theorem rank (f : Frame S X Y) (g : Frame S V Z) (C : Matrix R R ℂ) :
    (X*C*Zᵀ).rank = C.rank := by
  refine le_antisymm ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_
  simpa only [f.recover g] using
    (rank_mul_le_left (Yᵀ * (X*C*Zᵀ)) V).trans (rank_mul_le_right _ _)

theorem unit (f : Frame S X Y) (g : Frame S V Z)
    (c : X*C*Zᵀ ∈ S) (nc : C ≠ 0) : IsUnit C := by
  apply full_rank
  rw [← f.rank g C]
  apply f.least _ c
  intro he
  exact nc (by rw [← f.recover g C,he,Matrix.mul_zero,Matrix.zero_mul])

def corner (f : Frame S X Y) : Submonoid (Matrix R R ℂ) where
  carrier := {C | X*C*Yᵀ ∈ S}
  one_mem' := by rw [Set.mem_ofPred_eq,Matrix.mul_one]; exact f.mem
  mul_mem' {A B} a b := by
    have e := S.mul_mem a b
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (X*A),f.pair,
      Matrix.mul_one,Matrix.mul_assoc X A B] at e
    exact e

theorem full (f : Frame S X Y) : ∀ M ∈ f.corner, M ≠ 0 → IsUnit M :=
  fun _ h => f.unit f h

theorem saturated (f : Frame S X Y) (sat : Saturated S) : Saturated f.corner := by
  intro C hC
  change X*C*Yᵀ ∈ S
  apply sat
  let T := {A : Matrix D R ℂ | A*Yᵀ ∈ S}
  apply right_cone Yᵀ (S := tab '' T)
  · rintro A ⟨B,hB,e⟩
    rw [← tab_inj e]
    exact sub_total S hB
  apply left_cone X _ hC
  rintro A ⟨B,hB,e⟩
  rw [← tab_inj e]
  exact subset_cone _ ⟨X*B,hB,rfl⟩

end Frame
end Holant.Framework.Rows
