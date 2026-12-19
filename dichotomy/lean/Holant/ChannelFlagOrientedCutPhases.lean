import Holant.ChannelFlagUniformCutRoot
import Holant.ChannelFlagPhaseSum
import Holant.ClassicalRouteLayer
import Holant.ClassicalRouteReverse

/-! Construct a physical toral correction at the primitive cut of every
chosen oriented cycle, then sum the corrections at each incidence. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

abbrev PhaseTables := ∀ u, Local.Directions (s.r.localDirections u)
abbrev unregistered (t : s.PhaseTables) := s.Selection.Unregistered (s.r.updated s.adjusted t)
abbrev streams (t : s.PhaseTables) := Unregistered.Lists (s.flat t) (s.phased_supports t)
abbrev cycleShift (t : s.PhaseTables) :=
  Unregistered.shiftPerm (he := fun _ => rfl) (s.flat t) (s.phased_supports t) d.valid (s.phased_recurrent t)
abbrev cycles (t : s.PhaseTables) := Unregistered.Cycles (s.flat t) (s.phased_supports t) (s.cycleShift t)

structure RootedCut (s : EmpiricalScan d b) (t : s.PhaseTables) (scale e : ℕ) (a : s.unregistered t) where
  schedule : s.Selection.Schedule (fun _ => rfl) (formalAt a.val) (formalAt a.val)
  primitive : schedule.size = Unregistered.primitive (he := fun _ => rfl) d.valid (s.flat t)
    (s.phased_supports t) (s.phased_recurrent t) a
  word : schedule.follows (Unregistered.trace (s.flat t) (s.phased_supports t) a) 0
  display : Periodic d.pool (s.Selection.edgePlacement (formalAt a.val))
    (s.Selection.edgeSectors (formalAt a.val)) (schedule.rows d.valid (s.flat t)).relation scale
  coefficient : ∀ j, Channel.Op (SpaceAt (pointAt (formalAt a.val) j))
  actual : ∀ j, let x := pointAt (formalAt a.val) j
    (s.Selection.Travel (s.r.updated s.adjusted t) x x (coefficient j) ∧ display.reference j = s.Selection.liftMap (coefficient j)) ∨
      (display.reference j = Z (s.Selection.pointSpace x) (s.Selection.pointSpace x) ∧ coefficient j = 1)
  phase : d.sites.Kept a.val.1 → ℝ
  allowed : phase ∈ toral (d.sites.returnSet a.val.1) (s.r.Q a.val.1)
  lines : ∀ j i, let P := s.Selection.item a.val.1
    let E := uniformPower (Fintype.card D) scale e
    let l := E * Route.length (Fintype.card (D × D))
    ∃ z : ℂ,z ≠ 0 ∧ ((s.diagonal a.val.1).phaseAt j i phase)^l = z •
      Function.update (fun k : P.L.I => (1 : Channel.Op (P.L.T j k))) a.val.2.2 ((coefficient j)ᴴ ^ E) i

theorem rooted_cut (t : s.PhaseTables) {scale e : ℕ} (hm : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) (a : s.unregistered t) :
    Nonempty (RootedCut s t scale e a) := by
  obtain ⟨p,hp,hword⟩ := Unregistered.primitive_display (he := fun _ => rfl) d.valid (s.flat t)
    (s.phased_supports t) (s.phased_recurrent t) a
  obtain ⟨w⟩ := p.periodic d.valid (s.flat t) (s.phased_supports t) hm
  obtain ⟨M,δ,hδ,hM,hφ⟩ := s.uniform_cut_root he hbound t (formalAt a.val) p hm w
  exact ⟨⟨p,hp,hword,w,M,hM,δ,hδ,hφ⟩⟩

namespace RootedCut

variable {s} {t : s.PhaseTables} {scale e : ℕ} {a : s.unregistered t}
  (q : RootedCut s t scale e a)

def atPort (p : Σ u,I u) : d.sites.Kept p → ℝ :=
  if h : a.val.1 = p then h ▸ q.phase else 0

theorem atPort_mem (p : Σ u,I u) : q.atPort p ∈ toral (d.sites.returnSet p) (s.r.Q p) := by
  unfold atPort
  split
  · next h => subst p; exact q.allowed
  · exact Submodule.zero_mem _

end RootedCut

theorem assemble_cut_phases (t : s.PhaseTables) {scale e : ℕ} (hm : 0 < scale) (he : 0 < e)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e) :
    ∃ (q : ℕ) (hq : 0 < q)
      (hp : ∀ a k, Unregistered.trace (s.flat t) (s.phased_supports t) a (k+q) =
        Unregistered.trace (s.flat t) (s.phased_supports t) a k),
      let rev := Unregistered.reverseCycle (he := fun _ => rfl) (s.flat t) (s.phased_supports t)
        d.valid (s.phased_recurrent t) hq hp
      ∃ (a : s.cycles t → s.unregistered t) (keep : s.cycles t → Prop)
        (F : ∀ c, RootedCut s t scale e (a c)) (θ : s.PhaseTables),
        (∀ c, Quotient.mk'' (⟨Unregistered.trace (s.flat t) (s.phased_supports t) (a c),a c,rfl⟩ : s.streams t) = c) ∧
        (∀ c, keep (rev c) ↔ ¬ keep c) ∧
        let _ : Finite (s.streams t) := Set.finite_range _
        let _ : Fintype (s.cycles t) := Fintype.ofFinite _
        ∀ u i, s.r.angles (θ u) i = ∑ c, if keep c then (F c).atPort ⟨u,i⟩ else 0 := by
  obtain ⟨q,hq,hp,cut,keep,hcut,hr⟩ :=
    Unregistered.choose_oriented_cuts (he := fun _ => rfl) (s.flat t) (s.phased_supports t)
      d.valid (s.phased_recurrent t) (s.full.rotated s.diagonal d.valid t s.adjusted)
  have ha (c : s.cycles t) : ∃ a : s.unregistered t,
      Unregistered.trace (s.flat t) (s.phased_supports t) a = (cut c).val := (cut c).property
  choose a ha using ha
  let F := fun c => Classical.choice (s.rooted_cut t hm he hbound (a c))
  let _ : Finite (s.streams t) := Set.finite_range _
  let _ : Fintype (s.cycles t) := Fintype.ofFinite _
  let φ : s.cycles t → ∀ p, d.sites.Kept p → ℝ := fun c p => if keep c then (F c).atPort p else 0
  have hφ (c : s.cycles t) (p : Σ u,I u) : φ c p ∈ toral (d.sites.returnSet p) (s.r.Q p) := by
    by_cases h : keep c
    · simpa only [φ,ite_eq_left h] using (F c).atPort_mem p
    simpa only [φ,ite_eq_right h] using (Submodule.zero_mem (toral (d.sites.returnSet p) (s.r.Q p)))
  obtain ⟨θ,hθ⟩ := s.r.phases_of_sum φ hφ
  refine ⟨q,hq,hp,a,keep,F,θ,fun c => ?_,hr,hθ⟩
  exact (congrArg Quotient.mk'' (Subtype.ext (ha c))).trans (hcut c)

end Holant.Many.Restart.EmpiricalScan
