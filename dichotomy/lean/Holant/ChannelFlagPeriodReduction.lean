import Holant.ChannelFlagOrientedCutPhases
import Holant.ClassicalRoutePhaseSupport
import Holant.ClassicalRouteRotatePhase
import Holant.ClassicalRoutePeerStream

/-! It suffices to prove the corrected loop equation at a single selected
layer of each paired cycle. Rotate an actual loop to that layer, and
reverse the loop first when its orientation was not selected. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

abbrev initialPhase : s.PhaseTables := fun _ => 0

theorem initial_phase_input :
    s.r.updated s.adjusted s.initialPhase = filteredAt s.r s.adjusted :=
  funext fun u => phase_zero (s.adjusted u)

abbrev streamOf (a : s.unregistered s.initialPhase) : s.streams s.initialPhase :=
  ⟨Unregistered.trace (s.flat s.initialPhase) (s.phased_supports s.initialPhase) a,a,rfl⟩

abbrev cycleOf (a : s.unregistered s.initialPhase) : s.cycles s.initialPhase := Quotient.mk'' (s.streamOf a)

theorem period_of_selected_cuts (θ : s.PhaseTables) {q : ℕ} (hq : 0 < q)
    (hp : ∀ a k, Unregistered.trace (s.flat s.initialPhase) (s.phased_supports s.initialPhase) a (k+q) =
      Unregistered.trace (s.flat s.initialPhase) (s.phased_supports s.initialPhase) a k)
    (a : s.cycles s.initialPhase → s.unregistered s.initialPhase)
    (ha : ∀ c, s.cycleOf (a c) = c) (keep : s.cycles s.initialPhase → Prop)
    (hkeep : ∀ c, keep (Unregistered.reverseCycle (he := fun _ => rfl) (s.flat s.initialPhase)
      (s.phased_supports s.initialPhase) d.valid (s.phased_recurrent s.initialPhase) hq hp c) ↔ ¬ keep c)
    {e : ℕ}
    (at_cut : ∀ c, keep c → ∀ x : s.unregistered s.initialPhase, (s.streamOf x).val = (s.streamOf (a c)).val →
      ∀ {n : ℕ}, 0 < n → ∀ M, CountedTravel s.Selection (s.r.updated s.adjusted θ) x.val x.val M n →
        ∃ z : ℂ,z ≠ 0 ∧ M^e = z • 1) :
    s.Selection.Period (s.r.updated s.adjusted θ) e := by
  let H := d.valid
  let hf := s.flat s.initialPhase
  let hs := s.phased_supports s.initialPhase
  let hr := s.phased_recurrent s.initialPhase
  let hg := s.flat θ
  have hf' : s.Selection.Flat (filteredAt s.r s.adjusted) := s.initial_phase_input ▸ hf
  have hhit : s.Selection.hit (s.r.updated s.adjusted s.initialPhase) = s.Selection.hit (s.r.updated s.adjusted θ) := by
    rw [s.initial_phase_input]
    exact phased_hit s.diagonal H s.adjusted θ hf'.ready hg.ready
  have selected (x : s.unregistered s.initialPhase) (hsel : keep (s.cycleOf x)) {n : ℕ}
      (hn : 0 < n) {M : Channel.Op (SpaceAt x.val)}
      (g : CountedTravel s.Selection (s.r.updated s.adjusted θ) x.val x.val M n) :
      ∃ z : ℂ,z ≠ 0 ∧ M^e = z • 1 := by
    obtain ⟨T,hT⟩ := g.phase_history s.diagonal H s.adjusted θ hf'
    rw [← s.initial_phase_input] at hT
    have hc : (s.cycleShift s.initialPhase).SameCycle (s.streamOf x) (s.streamOf (a (s.cycleOf x))) :=
      Quotient.exact (ha (s.cycleOf x)).symm
    exact hT.rotate_to_stream (he := fun _ => rfl) H hf hs hr hg hn (s.streamOf (a (s.cycleOf x))) hc
      (fun y he A h => at_cut (s.cycleOf x) hsel y he hn A h)
  intro x hx M g
  let x' : s.unregistered s.initialPhase := ⟨x,fun hx' => hx (by rw [← hhit]; exact hx')⟩
  obtain ⟨n,g⟩ := g.counted
  by_cases hn : 0 < n
  · by_cases hk : keep (s.cycleOf x')
    · obtain ⟨z,_,h⟩ := selected x' hk hn g
      exact ⟨z,h⟩
    obtain ⟨L,hL⟩ := to_peer x
    let y := Unregistered.peerState x'
    have hRev : s.cycleOf y = Unregistered.reverseCycle (he := fun _ => rfl) hf hs H hr hq hp (s.cycleOf x') := by
      exact congrArg Quotient.mk'' (Unregistered.reverseAt_peer (he := fun _ => rfl) H hf hs x' hq hp).symm
    have hsel : keep (s.cycleOf y) := hRev.symm ▸ (hkeep _).mpr hk
    obtain ⟨z,_,h⟩ := selected y hsel hn (g.reverse_coefficients hL hL)
    exact ⟨z,(hL.reverse_scalar_power e z).mp h⟩
  have hn' : n = 0 := by omega
  subst n
  cases g
  exact ⟨1,by simp⟩

end Holant.Many.Restart.EmpiricalScan
