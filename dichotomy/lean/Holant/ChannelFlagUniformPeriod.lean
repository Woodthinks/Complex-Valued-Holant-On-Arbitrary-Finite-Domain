import Holant.ChannelFlagPeriodVisits
import Holant.ClassicalRoutePhaseFold

/-! The phase correction of the empirical scan gives a common period
for all unregistered actual pure cycles. The period only depends on the
alphabet and the external trace and torus multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route Slot.Toral
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

abbrev periodOrder (D : Type) [Fintype D] (scale e : ℕ) :=
  (Fintype.card D).factorial * RootedCut.rootOrder (D := D) (scale := scale) (e := e)

omit s [DecidableEq D] [Nonempty D] in
theorem periodOrder_pos (scale e : ℕ) : 0 < periodOrder D scale e :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.mul_pos (uniformPower_pos _ _ _) (Route.length_pos _))

theorem uniform_period {scale e : ℕ} (hscale : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) :
    ∃ θ : s.PhaseTables, s.Selection.Period (s.r.updated s.adjusted θ) (periodOrder D scale e) := by
  let t := s.initialPhase
  let hf := s.flat t
  let hs := s.phased_supports t
  let hr := s.phased_recurrent t
  let H := d.valid
  let l := RootedCut.rootOrder (D := D) (scale := scale) (e := e)
  obtain ⟨q,hq,hp,a,keep,F,θ,ha,hkeep,hθ⟩ := s.assemble_cut_phases t hscale he hbound
  let _ : Finite (s.streams t) := Set.finite_range _
  let _ : Fintype (s.cycles t) := Fintype.ofFinite _
  refine ⟨θ,s.period_of_selected_cuts θ hq hp a ha keep hkeep ?_⟩
  intro c hc x ex n hn T hT
  have ef : formalAt x.val = formalAt (a c).val := congrFun ex 0
  obtain ⟨i,ei⟩ := pointAt_of_formal ef
  obtain ⟨x,hx⟩ := x
  dsimp only at ei hT ex
  subst x
  let u : s.unregistered t := ⟨RootedCut.cutPoint (a c) i,hx⟩
  have hf' : s.Selection.Flat (filteredAt s.r s.adjusted) := s.initial_phase_input ▸ hf
  obtain ⟨M,hM⟩ := hT.phase_history s.diagonal H s.adjusted θ hf'
  rw [← s.initial_phase_input] at hM
  let j := (Fintype.card D).factorial
  have hj : 0 < j := Nat.factorial_pos _
  have hM' := (hM.power j).original
  have hword : (F c).schedule.follows (Unregistered.trace hf hs u) 0 := by rw [ex]; exact (F c).word
  have hsize : (F c).schedule.size = Unregistered.primitive (he := fun _ => rfl) H hf hs hr u := by
    rw [(F c).primitive]
    apply Nat.find_congr'
    intro m
    change (0 < m ∧ ∀ k, s.initialTrace (a c) (k+m) = s.initialTrace (a c) k) ↔
      (0 < m ∧ ∀ k, s.initialTrace u (k+m) = s.initialTrace u k)
    rw [show s.initialTrace u = s.initialTrace (a c) from ex]
  obtain ⟨rise,hrise,eqRise⟩ := (F c).power_multiple hscale he
  obtain ⟨K,hK⟩ := (F c).coefficient_on_stream i hx ex
  obtain ⟨m,_,hm,z,hz,hz'⟩ := hM'.projective_at_cut H hf hs hr (a := u) (Nat.mul_pos hn hj) hrise hscale
    (K.proportional hf) (F c).schedule hsize hword (F c).display hK
  obtain ⟨B,hB,hInv⟩ := ((F c).cutPower_proportional hx ex).unit_line
  have hpow : (M^j)^l = z • ((B : Channel.Op _)^m) := by
    have e₁ : (F c).display.power * Route.length (Fintype.card (D × D)) * rise = l := by
      rw [show l = uniformPower (Fintype.card D) scale e * Route.length (Fintype.card (D × D)) from rfl,
        eqRise,Nat.mul_right_comm]
    have e₂ : (F c).display.power*m*rise = uniformPower (Fintype.card D) scale e*m := by
      rw [eqRise,Nat.mul_right_comm]
    rw [e₁,e₂,pow_mul ((F c).coefficient i)] at hz'
    simpa only [hB,RootedCut.cutPower] using hz'
  exact hM.cancel_cut H s.adjusted t s.dual hf (pointPhase_toral θ)
    (exitPhase_toral H s.adjusted t θ s.dual) (F c).schedule.size_pos hm B hz hpow
    (pulled_visit_power F ha hq hp hkeep hθ hscale he hc hx ex B hInv)

end Holant.Many.Restart.EmpiricalScan
