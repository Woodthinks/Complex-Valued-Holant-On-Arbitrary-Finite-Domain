import Holant.ChannelFlagSplitting
import Holant.ChannelFlagGridUp

/-!
# Closing a covered graph by local and path tests
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Regular

open Module Finset Fiber Controlled Physical
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


  (F : C → Format D)
variable {g : Physical.Group K C D} {w : C → D → ℝ} {f d : Input K D I}

variable {Γ : Type} [_root_.Group Γ] (σ : C × Bool → Γ)
    (S : Surveys pin F f d)

variable [Fintype W] [Fintype C] [Fintype Γ] [DecidableEq C] [DecidableEq Γ]

theorem physical_closed {q N : ℕ} [CharP K q] (hq : (Fintype.card Γ).Coprime q)
    (hp : N < ringChar K) (μ : MatchedFlow pin p f)
    (hg : Graded (pinUp pin σ) (labels p Γ) (copies Γ f))
    (hc : ∀ c, (F c).Refines (p c))
    (hu : profiles pin p f d)
    (hr : Replay (pinUp pin σ) (labels p Γ) (formats F Γ) (copies Γ f))
    (hb : Link.Form.Budget (combined pin F S) N) :
    Packed.Closed (Physical.pack pin f) := by
  have hv := profiles.up pin p σ hu
  apply closed pin p σ hq μ hg (profiles.semistable _ _ hv)
  exact centered_split _ _ _ (up pin F σ S) (fun c => hc c.2) hv hr (budget_up pin F σ S hb) hp


end Regular

end Holant.Channel.Filtration