import Holant.ChannelFlagSurveys

/-!
# The centered splitting theorem

The replay of a physical decomposition needs to supply only the
block, position-algebra and label projections in the admissible
filtrations. All further changes are constructed simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber Controlled
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


  (F : C → Format D)
variable {g : Group K C D} {w : C → D → ℝ} {f d : Input K D I}

variable (S : Surveys pin F f d)

variable {N : ℕ}

def Replay (f : Input K D I) :=
  ∀ g : Group K C D, Respects p g → ∀ w, Centered p w →
    Safe pin (Many.Local.act pin g f) w → ∀ c, (F c).Found (g c) (w c)

theorem centered_split (hc : ∀ c, (F c).Refines (p c))
    (hu : profiles pin p f d) (hr : Replay pin p F f)
    (hb : Link.Form.Budget (combined pin F S) N)
    (hp : N < ringChar K) : TraceSplits pin p f := by
  intro g hg w hw h
  let a : Charts F g w := fun c => Classical.choice ((hr g hg w hw h c).split)
  have he := Charts.safe pin a h
  have hd := profiles.dual pin p hu (Charts.respects p a hc)
    (Charts.centered p a hc hg hw) he
  rw [← Charts.original a] at he hd
  obtain ⟨B,hB,hk⟩ := Link.Form.split_all hb hp (Charts.zero_sum a)
    (combined_test pin F S a he) (combined_opposite pin F S a hd)
  exact Charts.corrected_sites pin p a hc hg hB (combined_fixed pin F S a hk)


end Physical

end Holant.Channel.Filtration