import Holant.ChannelFlagPaintedCheck
import Holant.DescentInduction

/-!
# Replay and splitting certificates for descent

Known integral models often differ by scalar units on occupied label
tuples. Work on the reference tensor and its distinguished dual, then
transport the tests to these unit multiples. This separates the local
data from the number of sheets and from the chosen cover.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Regular

open Holant.Descent Controlled Physical
open scoped Classical

variable {k C W D : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W]
  [Fintype D] [DecidableEq D] {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D} {f a g d : Input k D I}
  {v : Place k}

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem copies_multiple {Γ : Type} [_root_.Group Γ] (σ : C × Bool → Γ)
    (h : Multiple pin p a f g) :
    Multiple (pinUp pin σ) (labels p Γ) (copies Γ a) (copies Γ f) (copies Γ g) :=
  fun u x => h u.2 x

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] in
theorem tested_of_profiles (u : profiles pin p f d) (n : ℕ) : Tested pin p f n := by
  intro Γ _ _ _ σ _
  exact profiles.semistable _ _ (profiles.up pin p σ u)

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] in
theorem Tested.multiple {n : ℕ} (ht : Tested pin p f n) (h : Multiple pin p a f g) :
    Tested pin p g n := by
  intro Γ _ _ _ σ he
  exact (ht σ he).multiple (copies_multiple σ h)

omit [Fintype C] [DecidableEq C] [Fintype W] [DecidableEq W] in
theorem Split.multiple {n : ℕ} (ht : Split pin p f n) (h : Multiple pin p a f g)
    (ha : ∀ u x,a u x ≠ 0) : Split pin p g n := by
  intro Γ _ _ _ σ he
  exact (ht σ he).multiple (copies_multiple σ h) fun u => ha u.2

structure Certificate (v : Place k) (pin : (Σ u,I u) ≃ C × Bool) (p : C → D → D)
    (f : Input k D I) where
  F : C → Format D
  h : Input ℂ D I
  dual : Input k D I
  N : ℕ
  large : max (Fintype.card D) N < ringChar k
  survey : Surveys pin F f dual
  refined : ∀ c, (F c).Refines (p c)
  marked : ∀ c, ReplayOp.Marked (F c) (p c)
  lifts : ReplayOp.Realizes v h f dual
  local_profiles : profiles pin p f dual
  replay : ReplayOp.Reports pin p v F h
  budget : Link.Form.Budget (combined pin F survey) N

namespace Certificate
variable (r : Certificate v pin p f)
omit [Fintype C] [DecidableEq C]

include r in
theorem split (n : ℕ) : Split pin p f n := by
  intro Γ _ _ _ σ _
  have hr := r.replay.checked σ (max_lt_iff.mp r.large).1 r.marked r.lifts
    r.local_profiles
  exact centered_split _ _ _ (up pin r.F σ r.survey) (fun c => r.refined c.2)
    (profiles.up pin p σ r.local_profiles) hr (budget_up pin r.F σ r.survey r.budget)
    (max_lt_iff.mp r.large).2

include r in
omit [Fintype W] in
theorem tested (n : ℕ) : Tested pin p f n := tested_of_profiles r.local_profiles n

include r in
theorem tests (n : ℕ) (h : Multiple pin p a f g) (ha : ∀ u x, a u x ≠ 0) :
    Tested pin p g n ∧ Split pin p g n :=
  ⟨Tested.multiple (r.tested n) h,Split.multiple (r.split n) h ha⟩

end Certificate
end Holant.Channel.Filtration.Regular
