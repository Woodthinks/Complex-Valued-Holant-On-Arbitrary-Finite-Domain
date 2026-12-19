import Holant.ScalarTransfer

/-! Global additive phase normalization from a controlled probe on
one cover. The equations hold on every local tuple, with a paired
change on each edge and a positive-end term in the designated torus. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {V E : Type} {L : E → Type} {A : V → Type}
    [Fintype V] [Fintype E] [∀ v, Fintype (A v)] [∀ e, Fintype (L e)]
variable {B Ω Ω' T : Type} [Fintype B]
namespace Network
variable {P : Network L A} {n : T → Cell A → ℕ}
variable {R : Type} [AddCommGroup R] [Fintype Ω]

variable (P) in
def Factor (U : ∀ e, Submodule ℝ (L e → ℝ)) (f : Cell A → ℝ) : Prop :=
  ∃ (z w : ∀ e,L e → ℝ) (c : V → ℝ), (∀ e,z e ∈ U e) ∧
    ∀ x, f x = P.pull false z x + (c x.1 + (P.pull false w x - P.pull true w x))

variable {m : Option (Cell A) → Cell A → ℕ}

theorem from_cover [Nonempty Ω] (F : P.Cover m B Ω)
    (hr : ∀ x, Incidence.integral (m (some x)) - Incidence.integral (m none) =
      P.matrix.relation x)
    {f : Cell A → ℝ} {d : ℕ} (hd : 0 < d)
    {U : ∀ e, Submodule ℝ (L e → ℝ)} (u : ∀ e : Ω × E, L e.2 → ℝ)
    (hu : ∀ e, u e ∈ U e.2)
    (h : ∀ t b, d • F.cost f t b = F.charge u t b) : P.Factor U f := by
  obtain ⟨z,hz,he⟩ := F.balance hd u hu h
  let g := f - P.pull false z
  obtain ⟨c,w,hw⟩ := P.residual g
  refine ⟨z,w,c,hz,fun x => ?_⟩
  have hy := hw x
  rw [← hr,map_sub,show pairing g (Incidence.integral (m (some x))) = 0 from he _,
    show pairing g (Incidence.integral (m none)) = 0 from he _,sub_zero,zero_add] at hy
  rw [← hy]
  change f x = _ + (f x - P.pull false z x)
  abel

end Network
end Holant.PhaseFlow
