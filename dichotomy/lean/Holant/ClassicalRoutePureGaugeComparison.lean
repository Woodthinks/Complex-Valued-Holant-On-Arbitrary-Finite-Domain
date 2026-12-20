import Holant.ClassicalRouteGaugeBridge
import Holant.ClassicalRouteVisitComparison

/-! The chosen projective native slice gives the actual route transfer
comparison once the endpoint slot lifts have been aligned. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Route.Comparison
open Matrix Oracle.Chart.Transfer Oracle.Transfer ClassicalSum.Cycle.Transition
open scoped Classical

variable {D A K L : Type} [Fintype D] [DecidableEq D] [Fintype A]
  [DecidableEq A] [Field K] [Field L] {ν : Descent.Place L} {ι : K →+* L}
  {d : ℕ} (e : Fin d ≃ D × D) (a b : SpinFrame D L)

local notation "A₀" => numberedGauge e (Prod.fst a)
local notation "B₀" => numberedGauge e (Prod.fst b)
local notation "U₀" => numberedGauge e (Prod.snd a)
local notation "V₀" => numberedGauge e (Prod.snd b)

/-- The physical and searched bridge formulas can use unrelated native
coordinates; the common projective column and endpoint gauges identify
both directions through the same place. -/
theorem pure_visit_projective_slots
    {P Q : Matrix (Fin d) (Fin d) ℂ} {P₀ Q₀ : Matrix (Fin d) (Fin d) L}
    (s : SlotLift P A) (t : SlotLift Q A) (s₀ : SlotLift P₀ A) (t₀ : SlotLift Q₀ A)
    (sourceU : Along ν s.U s₀.U) (sourceV : Along ν s.V s₀.V)
    (targetU : Along ν t.U t₀.U) (targetV : Along ν t.V t₀.V)
    {M N : Matrix A A ℂ} {M₀ N₀ : Matrix A A L}
    (forward : Along ν M M₀) (backward : Along ν N N₀)
    (F Fback G Gback : Matrix A A L)
    (left : Fback * F = 1) (right : Gback * G = 1) (right' : G * Gback = 1)
    (baseInverse : N₀ * M₀ = 1)
    (Us Ut : Matrix (Fin d) (A × A) L) (Vs Vt : Matrix (A × A) (Fin d) L)
    (R Rback : Matrix A A L) (c : L) (hc : c ≠ 0)
    (sourceUEq : Us = s₀.U * between Fback F)
    (sourceVEq : Vs = between F Fback * s₀.V)
    (targetUEq : Ut = t₀.U * between Gback G)
    (targetVEq : Vt = between G Gback * t₀.V)
    (pairEq : R = c • (F * M₀ * Gback)) (inverse : R * Rback = 1)
    (physicalForward physicalBackward : Matrix (Fin d) (Fin d) ℂ)
    (numericForward numericBackward : Matrix (Fin d) (Fin d) K)
    (pf : (A₀).U * physicalForward * (B₀).V = s.bridge t M N)
    (pb : (B₀).U * physicalBackward * (A₀).V = t.bridge s N M)
    (nf : (U₀).U * numericForward.map ι * (V₀).V = Us * between R Rback * Vt)
    (nb : (V₀).U * numericBackward.map ι * (U₀).V = Ut * between Rback R * Vs) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce ι Subtype.val_injective).reads a b
      (C physicalForward physicalBackward) (C numericForward numericBackward) := by
  obtain ⟨hforward,hbackward⟩ := sourceU.slot_bridge_projective_pair sourceV targetU targetV
    forward backward F Fback G Gback left right right' baseInverse Us Ut Vs Vt R Rback c hc
    sourceUEq sourceVEq targetUEq targetVEq pairEq inverse
  apply Comparison.pure_visit e a b
  · rwa [pf,nf]
  · rwa [pb,nb]

end Holant.Pauli.Route.Comparison
