import Holant.ChannelFlagCutTransport
import Holant.ChannelFlagPeriodReduction
import Holant.ClassicalRouteSlotPhase
import Holant.ClassicalRouteCycleClass

/-! At a selected cut, a pulled phase contributes the inverse reference
power exactly on the incoming visits separated by the primitive length.
Every outgoing visit and every other incoming visit contributes a scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route Slot.Toral
open scoped Classical ComplexOrder

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {scale e : ℕ}


abbrev initialTrace (s : EmpiricalScan d b) := Unregistered.trace (s.flat s.initialPhase) (s.phased_supports s.initialPhase)
abbrev initialInput (s : EmpiricalScan d b) := s.r.updated s.adjusted s.initialPhase

theorem cycle_of_prefix {x y : s.unregistered s.initialPhase} {n : ℕ} {M : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ}
    (h : CountedTravel s.Selection s.initialInput x.val y.val M n) : s.cycleOf y = s.cycleOf x := by
  have hcy := Unregistered.same_cycle_prefix (he := fun _ => rfl) d.valid (s.flat s.initialPhase)
    (s.phased_supports s.initialPhase) (s.phased_recurrent s.initialPhase) (x := x) (y := y) h
  exact (Quotient.sound (s := Equiv.Perm.SameCycle.setoid (s.cycleShift s.initialPhase)) hcy).symm

variable {a : s.cycles s.initialPhase → s.unregistered s.initialPhase} {keep : s.cycles s.initialPhase → Prop} {θ : s.PhaseTables}
  (F : ∀ c, RootedCut s s.initialPhase scale e (a c)) (ha : ∀ c, s.cycleOf (a c) = c)

include ha in
private theorem cut_lookup (y : s.unregistered s.initialPhase) (c : s.cycles s.initialPhase) (eq : s.initialTrace y = s.initialTrace (a c)) :
    s.cycleOf y = c := by
  have h : s.streamOf y = s.streamOf (a c) := Subtype.ext eq
  exact (congrArg (fun x : s.streams s.initialPhase => (Quotient.mk'' x : s.cycles s.initialPhase)) h).trans (ha c)

variable {q : ℕ} (hq : 0 < q)
  (hp : ∀ x k, s.initialTrace x (k+q) = s.initialTrace x k)
  (hkeep : ∀ c, keep (Unregistered.reverseCycle (he := fun _ => rfl) (s.flat s.initialPhase)
    (s.phased_supports s.initialPhase) d.valid (s.phased_recurrent s.initialPhase) hq hp c) ↔ ¬keep c)
  [Fintype (s.cycles s.initialPhase)]
  (hθ : ∀ u i, s.r.angles (θ u) i = ∑ c, if keep c then (F c).atPort ⟨u,i⟩ else 0)

include ha hq hp hkeep hθ in
theorem pulled_visit_power (hscale : 0 < scale) (he : 0 < e) {c : s.cycles s.initialPhase} (hc : keep c)
    {i : Labels (formalAt (a c).val)} (hi : ¬s.Selection.hit s.initialInput (RootedCut.cutPoint (a c) i))
    (ei : RootedCut.atLayer (a c) i hi)
    (B : (Channel.Op (SpaceAt (RootedCut.cutPoint (a c) i)))ˣ)
    (hInv : ((F c).cutPower i)ᴴ = normFactor ((F c).cutPower i) • (↑(B⁻¹) : Channel.Op _))
    (z : PulledPhase s.diagonal s.initialInput (RootedCut.cutPoint (a c) i) (pointPhase s.diagonal θ) (exitPhase s.diagonal θ)) :
    let l := RootedCut.rootOrder (D := D) (scale := scale) (e := e)
    ∃ d : ℂ,d ≠ 0 ∧ z.operator^l = d • (if markedVisit (F c).schedule.size z.address then ↑B⁻¹ else 1) := by
  let l := RootedCut.rootOrder (D := D) (scale := scale) (e := e)
  let x : s.unregistered s.initialPhase := ⟨RootedCut.cutPoint (a c) i,hi⟩
  let y : s.unregistered s.initialPhase := ⟨z.point,mt z.path.hit.mpr hi⟩
  have hx : s.cycleOf x = c := cut_lookup ha x c ei
  have hy : s.cycleOf y = c := (cycle_of_prefix z.path).trans hx
  have hprop := z.path.flat_proportional (s.flat s.initialPhase)
  have marked : s.initialTrace y = s.initialTrace (a c) ↔ (F c).schedule.size ∣ z.length := by
    have hprim : Unregistered.primitive (he := fun _ => rfl) d.valid (s.flat s.initialPhase)
        (s.phased_supports s.initialPhase) (s.phased_recurrent s.initialPhase) x =
      Unregistered.primitive (he := fun _ => rfl) d.valid (s.flat s.initialPhase)
        (s.phased_supports s.initialPhase) (s.phased_recurrent s.initialPhase) (a c) := by
      apply Nat.find_congr'
      intro m
      change (0 < m ∧ ∀ k, s.initialTrace x (k+m) = s.initialTrace x k) ↔
        (0 < m ∧ ∀ k, s.initialTrace (a c) (k+m) = s.initialTrace (a c) k)
      rw [show s.initialTrace x = s.initialTrace (a c) from ei]
    have hp' := z.path.trace_eq_iff_period_dvd (he := fun _ => rfl) d.valid (s.flat s.initialPhase)
      (s.phased_supports s.initialPhase) (s.phased_recurrent s.initialPhase) (x := x) (y := y)
    rw [hprim,← (F c).primitive] at hp'
    exact ⟨fun eq => hp'.mp (eq.trans ei.symm),fun h => (hp'.mpr h).trans ei⟩
  by_cases hout : z.exit = true
  · let u := Unregistered.peerState y
    have hr : s.cycleOf u = Unregistered.reverseCycle (he := fun _ => rfl) (s.flat s.initialPhase) (s.phased_supports s.initialPhase)
        d.valid (s.phased_recurrent s.initialPhase) hq hp c := by
      rw [← hy]
      exact congrArg Quotient.mk'' (Unregistered.reverseAt_peer (he := fun _ => rfl) d.valid
        (s.flat s.initialPhase) (s.phased_supports s.initialPhase) y hq hp).symm
    have noCut (j : s.cycles s.initialPhase) (hj : keep j) : s.initialTrace u ≠ s.initialTrace (a j) := by
      intro eq
      have heq := (cut_lookup ha u j eq).symm.trans hr
      exact ((hkeep c).mp (heq ▸ hj)) hc
    obtain ⟨b,hb,hb'⟩ := assembled_scalar F keep θ hθ u noCut
    have eQ : (exitPhase s.diagonal θ z.point)^l = b • 1 := exitPhase_scalar θ z.point l hb'
    have eq : z.operator*z.transfer = z.transfer*exitPhase s.diagonal θ z.point := by
      simpa only [PulledPhase.operator,hout,ite_true] using z.equation
    have es : (1 : Channel.Op (SpaceAt (RootedCut.cutPoint (a c) i))) * z.transfer =
        (1 : ℂ) • (z.transfer * (1 : Channel.Op (SpaceAt z.point))) := by simp only [Matrix.one_mul,Matrix.mul_one,one_smul]
    have ep := hprop.pull_power eq eQ es one_ne_zero
    exact ⟨b,hb,by simpa only [markedVisit,PulledPhase.address,hout,Bool.not_true,Bool.false_and,Bool.false_eq_true,
      ite_false,inv_one,mul_one] using ep⟩
  have hfalse : z.exit = false := Bool.eq_false_of_not_eq_true hout
  have eq : z.operator*z.transfer = z.transfer*pointPhase s.diagonal θ z.point := by
    simpa only [PulledPhase.operator,hfalse,Bool.false_eq_true,ite_false] using z.equation
  by_cases hm : (F c).schedule.size ∣ z.length
  · have ey := marked.mpr hm
    have ef : formalAt z.point = formalAt (a c).val := congrFun ey 0
    obtain ⟨j,hj⟩ := pointAt_of_formal ef
    obtain ⟨b,hb,hb'⟩ := assembled_line F keep θ hθ y c hc
      (fun l hl _ eq => hl ((cut_lookup ha y l eq).symm.trans hy))
    have ⟨jCount,hJ⟩ := hm
    cases z with
    | mk point length exit transfer path angle toral equation =>
      dsimp [y] at ey hb' hj hJ
      subst point
      change exit = false at hfalse
      subst exit
      change (F c).schedule.size ∣ length at hm
      obtain ⟨w,hw,hW⟩ := (F c).lines j (a c).val.2.2
      have hat : (F c).atPort (a c).val.1 = (F c).phase := by simp [RootedCut.atPort]
      have eP : (pointPhase s.diagonal θ (RootedCut.cutPoint (a c) j))^l = (b*w) • ((F c).cutPower j)ᴴ := by
        change pointPhase s.diagonal θ (RootedCut.cutPoint (a c) j) ^ l =
          b • (((s.diagonal (a c).val.1).phaseAt j (a c).val.2.2 ((F c).atPort (a c).val.1))^l) at hb'
        rw [hb',hat,hW,Function.update_self,RootedCut.cutPower,Matrix.conjTranspose_pow,smul_smul]
      have path' := path
      rw [hJ] at path'
      obtain ⟨d,hd,ed⟩ := (F c).cut_power_passage hscale he hi (mt path.hit.mpr hi) ei ey path'
      have E := hprop.pull_power eq eP (hprop.adjoint_intertwiner ed) (star_ne_zero.mpr hd)
      rw [hInv,smul_smul] at E
      refine ⟨b*w*(star d)⁻¹*normFactor ((F c).cutPower i),
        mul_ne_zero (mul_ne_zero (mul_ne_zero hb hw) (inv_ne_zero (star_ne_zero.mpr hd)))
          ((F c).cutPower_proportional hi ei).factor.1.ne',?_⟩
      simpa only [markedVisit,PulledPhase.address,Bool.not_false,Bool.true_and,hm,decide_true,ite_true] using E
  obtain ⟨b,hb,hb'⟩ := assembled_scalar F keep θ hθ y (fun j _ eq => by
    have ej := (cut_lookup ha y j eq).symm.trans hy
    subst j
    exact hm (marked.mp eq))
  have es : (1 : Channel.Op (SpaceAt (RootedCut.cutPoint (a c) i))) * z.transfer =
      (1 : ℂ) • (z.transfer * (1 : Channel.Op (SpaceAt z.point))) := by simp only [Matrix.one_mul,Matrix.mul_one,one_smul]
  have ep := hprop.pull_power eq hb' es one_ne_zero
  exact ⟨b,hb,by simpa only [markedVisit,PulledPhase.address,hfalse,Bool.not_false,Bool.true_and,hm,
    decide_false,Bool.false_eq_true,ite_false,inv_one,mul_one] using ep⟩

end Holant.Many.Restart.EmpiricalScan
