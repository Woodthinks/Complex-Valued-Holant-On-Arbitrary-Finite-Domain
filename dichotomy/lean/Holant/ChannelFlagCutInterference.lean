import Holant.ChannelFlagOrientedCutPhases

/-! A single cut correction has projectively trivial spectator effects
at the common root order. On its own axis, an unregistered position in
a different formal stream also gets the identity line. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.RootedCut

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {t : s.PhaseTables} {scale e : ℕ}
  {a : s.unregistered t} (q : RootedCut s t scale e a)

abbrev rootOrder := uniformPower (Fintype.card D) scale e * Route.length (Fintype.card (D × D))

theorem spectator (j : (s.Selection.item a.val.1).J) {i : (s.Selection.item a.val.1).L.I}
    (h : i ≠ a.val.2.2) : ∃ c : ℂ,c ≠ 0 ∧
      ((s.diagonal a.val.1).phaseAt j i q.phase) ^ rootOrder (D := D) (scale := scale) (e := e) = c • 1 := by
  obtain ⟨c,hc,h⟩ := q.lines j i
  exact ⟨c,hc,by simpa only [Function.update_of_ne ‹i ≠ a.val.2.2›] using h⟩

theorem coefficient_off_stream (j : Labels (formalAt a.val))
    (hu : ¬s.Selection.hit (s.r.updated s.adjusted t) (pointAt (formalAt a.val) j))
    (hd : Unregistered.trace (s.flat t) (s.phased_supports t) ⟨pointAt (formalAt a.val) j,hu⟩ ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) a) : q.coefficient j = 1 := by
  let W := s.Selection
  let x := formalAt a.val
  let U := pointAt x j
  have hp := (Unregistered.primitive_spec (he := fun _ => rfl) d.valid (s.flat t)
    (s.phased_supports t) (s.phased_recurrent t) a).2
  rw [← q.primitive] at hp
  have hZ := q.schedule.product_off_stream d.valid (s.flat t) (s.phased_supports t) q.display q.word hp j hu hd
  rcases q.actual j with ⟨hT,hA⟩|⟨_,h⟩
  · exfalso
    obtain ⟨_,hLeap⟩ := Unregistered.next_step (s.flat t) (s.phased_supports t) ⟨U,hu⟩
    have hr := hLeap.start_rank
    let rows := (q.schedule.rows d.valid (s.flat t)).close
    obtain ⟨paths⟩ := rows.paths d.valid (W.edgeSectors_sectors x) (Route.length_pos (Fintype.card (D × D)))
    have hP : Step (W.edgeSectors x j) (W.edgeSectors x j) (W.embedded (q.coefficient j))
        (q.display.reference j) True := by
      rw [hA]
      exact W.embedded_step (x := U) (y := U) (hT.proportional (s.flat t))
    have hS := point_support U
    have hQ : Step (W.edgeSectors x j) (W.edgeSectors x j) 0 (q.display.reference j) False :=
      ⟨hS,hS,fun h => h.elim,fun _ => hZ⟩
    exact Both.contradiction d.valid (paths.comparable (q.display.closed j) (q.display.closed j)) hP hQ hr
  exact h

theorem off_stream (j : Labels (formalAt a.val))
    (hu : ¬s.Selection.hit (s.r.updated s.adjusted t) (pointAt (formalAt a.val) j))
    (hd : Unregistered.trace (s.flat t) (s.phased_supports t) ⟨pointAt (formalAt a.val) j,hu⟩ ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) a) :
    ∃ c : ℂ,c ≠ 0 ∧ ((s.diagonal a.val.1).phaseAt j a.val.2.2 q.phase) ^
      rootOrder (D := D) (scale := scale) (e := e) = c • 1 := by
  obtain ⟨c,hc,h⟩ := q.lines j a.val.2.2
  exact ⟨c,hc,by simpa only [Function.update_self,q.coefficient_off_stream j hu hd,Matrix.conjTranspose_one,one_pow] using h⟩

theorem coefficient_on_stream (j : Labels (formalAt a.val))
    (hu : ¬s.Selection.hit (s.r.updated s.adjusted t) (pointAt (formalAt a.val) j))
    (he : Unregistered.trace (s.flat t) (s.phased_supports t) ⟨pointAt (formalAt a.val) j,hu⟩ =
      Unregistered.trace (s.flat t) (s.phased_supports t) a) :
    let x := pointAt (formalAt a.val) j
    s.Selection.Travel (s.r.updated s.adjusted t) x x (q.coefficient j) ∧
      q.display.reference j = s.Selection.liftMap (q.coefficient j) := by
  let U : s.unregistered t := ⟨pointAt (formalAt a.val) j,hu⟩
  let hf := s.flat t
  let hs := s.phased_supports t
  let hr := s.phased_recurrent t
  let H := d.valid
  have hsize : q.schedule.size = Unregistered.primitive (he := fun _ => rfl) H hf hs hr U := by
    have h₁ := Unregistered.primitive_spec (he := fun _ => rfl) H hf hs hr a
    have h₂ := Unregistered.primitive_spec (he := fun _ => rfl) H hf hs hr U
    have eq : ∀ n, Unregistered.ReturnsAt hf hs U n ↔ Unregistered.ReturnsAt hf hs a n := by
      intro n
      unfold Unregistered.ReturnsAt
      rw [show Unregistered.trace hf hs U = Unregistered.trace hf hs a from he]
    rw [q.primitive]
    exact Nat.le_antisymm (Nat.find_min' (Unregistered.exists_primitive (he := fun _ => rfl) H hf hs hr a)
      ((eq _).mp h₂)) (Nat.find_min' (Unregistered.exists_primitive (he := fun _ => rfl) H hf hs hr U) ((eq _).mpr h₁))
  have hword : q.schedule.follows (Unregistered.trace hf hs U) 0 := by
    rw [show Unregistered.trace hf hs U = Unregistered.trace hf hs a from he]
    exact q.word
  rcases q.actual j with h|⟨hZ,_⟩
  · exact h
  exfalso
  obtain ⟨K,hK⟩ := q.schedule.pure_reference_at_cut H hf hs hr (a := U) hsize hword q.display
  obtain ⟨_,hLeap⟩ := Unregistered.next_step hf hs U
  let rows := (q.schedule.rows H hf).close
  obtain ⟨paths⟩ := rows.paths H (s.Selection.edgeSectors_sectors (formalAt a.val))
    (Route.length_pos (Fintype.card (D × D)))
  have hS := point_support U.val
  have hQ : Step (s.Selection.pointSpace U.val) (s.Selection.pointSpace U.val) 0 (q.display.reference j) False :=
    ⟨hS,hS,fun h => h.elim,fun _ => hZ⟩
  exact Both.contradiction H (paths.comparable (q.display.closed j) (q.display.closed j)) hK hQ hLeap.start_rank

theorem other_layer (x : s.unregistered t)
    (h : Unregistered.trace (s.flat t) (s.phased_supports t) x ≠
      Unregistered.trace (s.flat t) (s.phased_supports t) a) :
    ∃ c : ℂ,c ≠ 0 ∧
      ((s.diagonal x.val.1).phaseAt x.val.2.1 x.val.2.2 (q.atPort x.val.1)) ^
        rootOrder (D := D) (scale := scale) (e := e) = c • 1 := by
  obtain ⟨⟨p,j,i⟩,hx⟩ := x
  by_cases hp : a.val.1 = p
  · subst p
    have he : q.atPort a.val.1 = q.phase := by simp [RootedCut.atPort]
    change (Unregistered.trace (s.flat t) (s.phased_supports t) ⟨⟨a.val.1,j,i⟩,hx⟩ ≠ _) at h
    change ∃ c : ℂ,c ≠ 0 ∧ ((s.diagonal a.val.1).phaseAt j i (q.atPort a.val.1)) ^ _ = c • 1
    rw [he]
    by_cases hi : i = a.val.2.2
    · subst i
      exact q.off_stream j hx h
    exact q.spectator j hi
  have he : q.atPort p = 0 := by simp only [RootedCut.atPort,dite_eq_right hp]
  refine ⟨1,one_ne_zero,?_⟩
  change ((s.diagonal p).phaseAt j i (q.atPort p)) ^ _ = (1 : ℂ) • 1
  rw [he]
  change angleGate _ (Slot.Toral.axis _ _ 0) ^ _ = _
  rw [map_zero,Channel.angleGate_zero,one_pow,one_smul]

end Holant.Many.Restart.EmpiricalScan.RootedCut
