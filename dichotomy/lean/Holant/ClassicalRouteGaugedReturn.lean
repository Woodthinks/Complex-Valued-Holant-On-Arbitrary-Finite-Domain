import Holant.ClassicalRouteNativePath
import Holant.ClassicalRouteFieldComparison

/-! The same slot frames that read the original physical vertex supply
the arithmetic model of a closed transfer. Projective local coefficient
lifts compose before forming the terminal model. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Slot.Hilbert Slot.Toral
open scoped Classical ComplexOrder

variable {α D V K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} [Field K]

structure SlotFrameRead (v : Descent.Place K) (g : Route.Coordinates D ℂ) (x : W.Point) where
  U : Matrix D (SpaceAt x × SpectatorAt x) K
  V : Matrix (SpaceAt x × SpectatorAt x) D K
  primal : Along v (g.U * spinChart x) U
  dual : Along v ((spinChart x)ᴴ * g.V) V
  reciprocal : V * U = 1
  spinUnit : (Fintype.card (SpaceAt x) : K) ≠ 0
  spectatorUnit : (Fintype.card (SpectatorAt x) : K) ≠ 0

namespace SlotFrameRead

variable {v : Descent.Place K} {g : Route.Coordinates D ℂ} {x : W.Point}
  (r : SlotFrameRead v g x)

include r

theorem pure_model {T : MapOn (D × D) K} {M : Op (SpaceAt x)} (prop : Proportional M)
    {M' N' : Matrix (SpaceAt x) (SpaceAt x) K}
    (hm : Along v ((normFactor M)⁻¹ • M) M') (hn : Along v Mᴴ N')
    (actual : Along v (g.matrixLift.reframe g.matrixLift (W.liftMap M)) T) :
    ∃ s : ClosedNativeReturn T, s.pureReturn ∧ (letI := s.spinFinite; s.M.trace ≠ 0 ↔ M'.trace ≠ 0) := by
  rw [liftMap_native M prop] at actual
  have p : Support (1 : Matrix (SpaceAt x) (SpaceAt x) K) :=
    ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact r.spinUnit⟩
  exact Along.gauged_pure_slot_model g r.primal r.dual r.spectatorUnit r.reciprocal hm hn p
    (Along.pure_of_normalized_adjoint prop hm hn) actual

theorem reset_model {T : MapOn (D × D) K}
    (actual : Along v (g.matrixLift.reframe g.matrixLift (Z (W.pointSpace x) (W.pointSpace x))) T) :
    ∃ s : ClosedNativeReturn T, ¬s.pureReturn := by
  have e : W.pointSpace x = Channel.expand (lift (spinChart x)) (C (1 : Op (SpaceAt x)) 1) := by
    change Slot.Hilbert.space (spinChart x) = _
    rw [Route.Coordinates.C_ident,Channel.expand,Matrix.mul_one,Slot.Hilbert.space]
  rw [e] at actual
  have p : Support (1 : Matrix (SpaceAt x) (SpaceAt x) K) :=
    ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact r.spinUnit⟩
  exact Along.gauged_reset_slot_model g r.primal r.dual r.spectatorUnit r.reciprocal Along.one p actual

end SlotFrameRead

variable {v : Descent.Place K} {g : Route.Coordinates D ℂ} {x : W.Point}
  {f : ∀ u, Change.Config (Local I (fun _ => D) u) → ℂ}

theorem ActualRow.gauged_native (hf : W.Flat f) {T : MapOn (D × D) K} {A : MapOn (D × D) ℂ}
    (row : W.ActualRow f x x A) (chart : SlotFrameRead v g x)
    (actual : Along v (g.matrixLift.reframe g.matrixLift A) T)
    (localLift : ∀ {a b : W.Point} {M : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b M →
      ∃ c : ℂ, ∃ M' N', c ≠ 0 ∧ Along v ((normFactor (c • M))⁻¹ • (c • M)) M' ∧ Along v (c • M)ᴴ N') :
    Nonempty (ClosedNativeReturn T) := by
  rcases row with ⟨M,travel,rfl⟩|rfl
  · obtain ⟨c,M',N',hc,hM,hN⟩ := travel.projective_lifts hf localLift
    have physical : Along v (g.matrixLift.reframe g.matrixLift (W.liftMap (c • M))) T := by
      rw [liftMap_projective_invariant M hc]
      exact actual
    obtain ⟨model,_⟩ := chart.pure_model ((travel.proportional hf).scale hc) hM hN physical
    exact ⟨model⟩
  · obtain ⟨model,_⟩ := chart.reset_model actual
    exact ⟨model⟩

end Holant.Pauli.Sites.Selection
