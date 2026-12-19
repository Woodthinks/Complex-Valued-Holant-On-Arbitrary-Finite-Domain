import Holant.ClassicalRouteCutHolonomy
import Holant.ClassicalRouteMacroWalk
import Holant.ClassicalRouteProjective

/-! Read the bounded loop equation in the original, undoubled slot
coordinates. The extra power can include the trace and torus multipliers
from the physical realization. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open Slot.Toral
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

include hs in
theorem Schedule.loop_coefficients {x : W.Formal} (s : Schedule W he x x) {scale : ℕ}
    (hscale : 0 < scale)
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale)
    {j : Labels x} {M T : Op (SpaceAt (pointAt x j))} {m e : ℕ}
    (hm : 0 < m) (he' : 0 < e) (hrank : 1 < (W.edgeSectors x j).rank)
    (hM : Proportional M) (hT : Proportional T)
    (h : walk (s.rows H hf).relation m j j (W.liftMap M))
    (hT' : w.reference j = W.liftMap T) :
    ∃ c : ℂ, c ≠ 0 ∧ M ^ (w.power * Route.length (Fintype.card (D × D)) * e) =
      c • T ^ (w.power*m*e) := by
  let rows := (s.rows H hf).close
  have htot := s.rows_total H hf hs
  let Q := W.edgeSectors_sectors x
  let L := rows.cut H Q htot.1 htot.2
  have hp : L.Reference m j (W.liftMap M) :=
    ⟨hrank,h,_,W.embedded_step (x := pointAt x j) (y := pointAt x j) hM⟩
  have heq := rows.loop_equation H Q htot.1 htot.2 w j hm hp
  rw [hT'] at heq
  have hp' := congrArg (fun A : Transfer (D := D) => A ^ e) heq
  simp only [← pow_mul] at hp'
  have h₁ := Nat.mul_pos (Nat.mul_pos (w.positive hscale) (Route.length_pos (Fintype.card (D × D)))) he'
  have h₂ := Nat.mul_pos (Nat.mul_pos (w.positive hscale) hm) he'
  rw [liftMap_pow hM h₁,liftMap_pow hT h₂] at hp'
  exact liftMap_projective (hT.pow _) hp'.symm

omit [DecidableEq D] in
include hf in
theorem CountedTravel.flat_proportional {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    {n : ℕ} (g : CountedTravel W f x y M n) : Proportional M := by
  induction g with
  | start => exact Proportional.id
  | next _ t ih => exact ih.mul (t.proportional hf)

theorem CountedTravel.projective_at_cut (hr : W.Recurrent f) {a : W.Unregistered f}
    {M T : Op (SpaceAt a.val)} {n e scale : ℕ} (hn : 0 < n) (he' : 0 < e) (hscale : 0 < scale)
    (g : CountedTravel W f a.val a.val M n) (hT : Proportional T)
    (s : Schedule W he (formalAt a.val) (formalAt a.val))
    (hsize : s.size = Unregistered.primitive (he := he) H hf hs hr a)
    (hword : s.follows (Unregistered.trace hf hs a) 0)
    (w : Periodic S (W.edgePlacement (formalAt a.val)) (W.edgeSectors (formalAt a.val))
      (s.rows H hf).relation scale) (ht : w.reference (sectorAt a.val) = W.liftMap T) :
    ∃ m : ℕ, 0 < m ∧ n = s.size*m ∧ ∃ c : ℂ,c ≠ 0 ∧
      M ^ (w.power * Route.length (Fintype.card (D × D)) * e) = c • T ^ (w.power*m*e) := by
  have hM := g.flat_proportional hf
  obtain ⟨m,hm,hL,hrow⟩ := g.at_cut H hf hs hr hn s hsize hword
  have hrank : 1 < (W.edgeSectors (formalAt a.val) (sectorAt a.val)).rank := by
    obtain ⟨R,hR⟩ := Unregistered.next_step hf hs a
    exact hR.start_rank
  exact ⟨m,hm,hL,s.loop_coefficients H hf hs hscale w hm he' hrank hM hT hrow ht⟩

end Holant.Pauli.Sites.Selection
