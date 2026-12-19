import Holant.ChannelFlagPriced
import Holant.ChannelFlagAcceptance

/-! Local descent for arbitrary finite palettes. Gauss prolongation gives
places satisfying the exclusions for every sufficiently large prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration
open Descent Spectra Pauli
open scoped Classical

theorem large_avoiding (D : Type) [Fintype D] [DecidableEq D] (b : ℕ) (M : Finset ℂ) :
    ∃ E : Set ℂ,E.Finite ∧ ∀ (k : Type) [Field k] (v : Place k),
      v.Avoids E → coverSize D b < ringChar k → Large v D b M := by
  obtain ⟨A,hA⟩ := Local.accept_all D b M
  let m := Sites.budget (Fintype.card D) b
  refine ⟨(A : Set ℂ) ∪ Mass.scan m (margins D b M),
    A.finite_toSet.union (Mass.scan_finite (margins_finite D b M) m),?_⟩
  exact fun k _ v hv hp =>
    ⟨hA k v (fun z hz => hv z (.inl hz)),fun z hz => hv z (.inr hz),hp⟩

end Holant.Channel.Filtration
