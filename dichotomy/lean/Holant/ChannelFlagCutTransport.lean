import Holant.ChannelFlagAssembledPhaseLines
import Holant.ClassicalRoutePathSegments
import Holant.ClassicalRoutePhaseVisits
import Holant.ClassicalRouteProjectivePull

/-! The chosen cut reference power is transported projectively along
any whole number of primitive passages. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.RootedCut

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route Slot.Toral
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {t : s.PhaseTables} {scale e : ℕ}
  {a : s.unregistered t} (q : RootedCut s t scale e a)

abbrev cutPoint (a : s.unregistered t) := pointAt (formalAt a.val)

abbrev atLayer (a : s.unregistered t) (i : Labels (formalAt a.val))
    (h : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a i)) : Prop :=
  Unregistered.trace (s.flat t) (s.phased_supports t) ⟨cutPoint a i,h⟩ =
    Unregistered.trace (s.flat t) (s.phased_supports t) a

abbrev cutPower (j : Labels (formalAt a.val)) := q.coefficient j ^ uniformPower (Fintype.card D) scale e

theorem cutPower_proportional {i : Labels (formalAt a.val)}
    (hi : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a i)) (ei : atLayer a i hi) :
    Proportional (q.cutPower i) := ((q.coefficient_on_stream i hi ei).1.proportional (s.flat t)).pow _

theorem power_multiple (hscale : 0 < scale) (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ uniformPower (Fintype.card D) scale e = q.display.power*m := by
  have hp := q.display.divides_uniformPower hscale he Nat.one_pos (s.Selection.item a.val.1).size
    (Nat.one_le_pow _ _ Fintype.card_pos)
  have hd : q.display.power ∣ uniformPower (Fintype.card D) scale e := by
    exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hp
  obtain ⟨m,hm⟩ := hd
  exact ⟨m,Nat.pos_of_ne_zero (fun hz => (uniformPower_pos (Fintype.card D) scale e).ne' (by rw [hm,hz,Nat.mul_zero])),hm⟩

theorem cut_power_step (hscale : 0 < scale) (he : 0 < e) {i j : Labels (formalAt a.val)}
    (hi : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a i))
    (hj : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a j)) (ei : atLayer a i hi) (ej : atLayer a j hj)
    {M : Matrix (SpaceAt (cutPoint a i)) (SpaceAt (cutPoint a j)) ℂ}
    (g : CountedTravel s.Selection (s.r.updated s.adjusted t) (cutPoint a i) (cutPoint a j) M q.schedule.size) :
    ∃ c : ℂ,c ≠ 0 ∧ q.cutPower i * M = c • (M * q.cutPower j) := by
  obtain ⟨m,hm,hE⟩ := q.power_multiple hscale he
  let H := d.valid
  let hf := s.flat t
  let hs := s.phased_supports t
  obtain ⟨Mi,eMi⟩ := q.coefficient_on_stream i hi ei
  obtain ⟨Mj,eMj⟩ := q.coefficient_on_stream j hj ej
  have hrank (u : s.unregistered t) : 1 < (s.Selection.pointSpace u.val).rank := by
    obtain ⟨_,h⟩ := Unregistered.next_step hf hs u
    exact h.start_rank
  have word : q.schedule.follows (Unregistered.trace hf hs ⟨cutPoint a i,hi⟩) 0 := by rw [ei]; exact q.word
  have hrow := q.schedule.passage_coefficients H hf hs hscale q.display
    (hrank ⟨cutPoint a i,hi⟩) (hrank ⟨cutPoint a j,hj⟩) (Mi.proportional hf) (Mj.proportional hf)
    (g.flat_proportional hf) (g.one_period H hf hs q.schedule hi word) eMi eMj hm
  simpa only [cutPower,hE] using hrow

theorem cut_power_passage (hscale : 0 < scale) (he : 0 < e) {i j : Labels (formalAt a.val)}
    (hi : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a i))
    (hj : ¬s.Selection.hit (s.r.updated s.adjusted t) (cutPoint a j)) (ei : atLayer a i hi) (ej : atLayer a j hj)
    {M : Matrix (SpaceAt (cutPoint a i)) (SpaceAt (cutPoint a j)) ℂ} {m : ℕ}
    (g : CountedTravel s.Selection (s.r.updated s.adjusted t) (cutPoint a i) (cutPoint a j) M (q.schedule.size*m)) :
    ∃ c : ℂ,c ≠ 0 ∧ q.cutPower i * M = c • (M * q.cutPower j) := by
  induction m generalizing j M with
  | zero =>
    have g' := g
    rw [Nat.mul_zero] at g'
    cases g'
    exact ⟨1,one_ne_zero,by simp⟩
  | succ m ih =>
    rw [Nat.mul_succ] at g
    obtain ⟨z,L,R,hL,hR,rfl⟩ := g.split_at
    have hz := mt hL.hit.mpr hi
    let u : s.unregistered t := ⟨z,hz⟩
    have eu : Unregistered.trace (s.flat t) (s.phased_supports t) u =
        Unregistered.trace (s.flat t) (s.phased_supports t) a := by
      rw [hL.trace_shift (he := fun _ => rfl) d.valid (s.flat t) (s.phased_supports t) hi hz,ei,q.primitive]
      exact funext (fun k => Unregistered.repeat_primitive (he := fun _ => rfl) d.valid
        (s.flat t) (s.phased_supports t) (s.phased_recurrent t) a k m)
    have ez : formalAt z = formalAt a.val := congrFun eu 0
    obtain ⟨l,el⟩ := pointAt_of_formal ez
    dsimp [u] at eu
    subst z
    obtain ⟨c,hc,ec⟩ := ih hz eu hL
    obtain ⟨d,hd,ed⟩ := q.cut_power_step hscale he hz hj eu ej hR
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [← Matrix.mul_assoc,ec,Matrix.smul_mul,Matrix.mul_assoc,ed,Matrix.mul_smul,smul_smul,← Matrix.mul_assoc]

end Holant.Many.Restart.EmpiricalScan.RootedCut
