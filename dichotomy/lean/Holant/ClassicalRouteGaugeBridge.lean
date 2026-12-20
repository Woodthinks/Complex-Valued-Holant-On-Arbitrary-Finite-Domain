import Holant.ClassicalRouteVisitComparison
import Holant.MachineRouteBridgeGauge

/-! The searched native coordinates may have arbitrary invertible
gauges. Their endpoint matrices cancel those gauges before the
physical transfer is compared through the common place. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Oracle.Transfer
open scoped Classical

namespace SlotCoordinates
variable {X A K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Field K]
  {P : Matrix X X K}

/-- Transport a rectangular slot lift through an invertible outer
coordinate frame. -/
def reframe (s : SlotLift P A) (g : Pauli.Route.Coordinates X K) :
    SlotLift (g.U * P * g.V) A where
  U := g.U * s.U
  V := s.V * g.V
  project := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc s.U s.V,s.project,Matrix.mul_assoc]
  inverse := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc g.V g.U,g.vu,Matrix.one_mul,s.inverse]

end SlotCoordinates

variable {X A B K : Type} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Field K] {ν : Descent.Place K}
  {P Q : Matrix X X ℂ} {P' Q' : Matrix X X K}
  {s : SlotLift P A} {t : SlotLift Q B} {s₀ : SlotLift P' A} {t₀ : SlotLift Q' B}

/-- Applying the same integral native units to both endpoint slot lifts
preserves the two rectangular Along comparisons. -/
theorem slot_lift_gauge
    (sourceU : Along ν s.U s₀.U) (sourceV : Along ν s.V s₀.V)
    {F Fback : Matrix A A ℂ} {G Gback : Matrix A A K}
    (forward : Along ν F G) (backward : Along ν Fback Gback)
    (left : Fback * F = 1) (right : F * Fback = 1)
    (left' : Gback * G = 1) (right' : G * Gback = 1) :
    Along ν ((s.gauge F Fback left right).U) ((s₀.gauge G Gback left' right').U) ∧
      Along ν ((s.gauge F Fback left right).V) ((s₀.gauge G Gback left' right').V) := by
  exact ⟨sourceU.mul (backward.between_pair forward),
    (forward.between_pair backward).mul sourceV⟩

/-- A common-place bridge remains valid after independent source and
target gauge changes in the searched numerical frame. -/
theorem slot_bridge_gauged
    (source : Along ν s.U s₀.U) (target : Along ν t.V t₀.V)
    {M : Matrix A B ℂ} {N : Matrix B A ℂ}
    {M₀ : Matrix A B K} {N₀ : Matrix B A K}
    (forward : Along ν M M₀) (backward : Along ν N N₀)
    (F Fback : Matrix A A K) (G Gback : Matrix B B K)
    (left : Fback * F = 1) (right : Gback * G = 1)
    (Us : Matrix X (A × A) K) (Vt : Matrix (B × B) X K)
    (R : Matrix A B K) (Rback : Matrix B A K)
    (sourceEq : Us = s₀.U * between Fback F)
    (targetEq : Vt = between G Gback * t₀.V)
    (pairEq : R = F * M₀ * Gback) (inverseEq : Rback = G * N₀ * Fback) :
    Along ν (s.bridge t M N) (Us * between R Rback * Vt) := by
  have base := source.slot_bridge target forward backward
  rw [sourceEq,targetEq,pairEq,inverseEq,
    Oracle.Transfer.embedded_bridge_gauge_cancel s₀.U t₀.V F Fback G Gback left right M₀ N₀]
  exact base

/-- Both directions use the same two gauges and the same physical
primal/reciprocal pair. -/
theorem slot_bridge_gauged_pair
    (sourceU : Along ν s.U s₀.U) (sourceV : Along ν s.V s₀.V)
    (targetU : Along ν t.U t₀.U) (targetV : Along ν t.V t₀.V)
    {M : Matrix A B ℂ} {N : Matrix B A ℂ}
    {M₀ : Matrix A B K} {N₀ : Matrix B A K}
    (forward : Along ν M M₀) (backward : Along ν N N₀)
    (F Fback : Matrix A A K) (G Gback : Matrix B B K)
    (left : Fback * F = 1) (right : Gback * G = 1)
    (Us : Matrix X (A × A) K) (Vs : Matrix (A × A) X K)
    (Ut : Matrix X (B × B) K) (Vt : Matrix (B × B) X K)
    (R : Matrix A B K) (Rback : Matrix B A K)
    (sourceUEq : Us = s₀.U * between Fback F)
    (sourceVEq : Vs = between F Fback * s₀.V)
    (targetUEq : Ut = t₀.U * between Gback G)
    (targetVEq : Vt = between G Gback * t₀.V)
    (pairEq : R = F * M₀ * Gback) (inverseEq : Rback = G * N₀ * Fback) :
    Along ν (s.bridge t M N) (Us * between R Rback * Vt) ∧
      Along ν (t.bridge s N M) (Ut * between Rback R * Vs) := by
  constructor
  · exact sourceU.slot_bridge_gauged targetV forward backward F Fback G Gback left right
      Us Vt R Rback sourceUEq targetVEq pairEq inverseEq
  · exact targetU.slot_bridge_gauged sourceV backward forward G Gback F Fback right left
      Ut Vs Rback R targetUEq sourceVEq inverseEq pairEq

/-- A nonzero projective factor on the selected numeric column is
absorbed into the source gauge; the machine inverse fixes its reciprocal. -/
theorem slot_bridge_projective_pair
    {Q₁ : Matrix X X ℂ} {Q₀ : Matrix X X K}
    {t' : SlotLift Q₁ A} {t₁ : SlotLift Q₀ A}
    (sourceU : Along ν s.U s₀.U) (sourceV : Along ν s.V s₀.V)
    (targetU : Along ν t'.U t₁.U) (targetV : Along ν t'.V t₁.V)
    {M N : Matrix A A ℂ} {M₀ N₀ : Matrix A A K}
    (forward : Along ν M M₀) (backward : Along ν N N₀)
    (F Fback G Gback : Matrix A A K)
    (left : Fback * F = 1) (right : Gback * G = 1) (right' : G * Gback = 1)
    (baseInverse : N₀ * M₀ = 1)
    (Us Ut : Matrix X (A × A) K) (Vs Vt : Matrix (A × A) X K)
    (R Rback : Matrix A A K) (c : K) (hc : c ≠ 0)
    (sourceUEq : Us = s₀.U * between Fback F)
    (sourceVEq : Vs = between F Fback * s₀.V)
    (targetUEq : Ut = t₁.U * between Gback G)
    (targetVEq : Vt = between G Gback * t₁.V)
    (pairEq : R = c • (F * M₀ * Gback)) (inverse : R * Rback = 1) :
    Along ν (s.bridge t' M N) (Us * between R Rback * Vt) ∧
      Along ν (t'.bridge s N M) (Ut * between Rback R * Vs) := by
  have back : Rback = c⁻¹ • (G * N₀ * Fback) :=
    Oracle.Transfer.projective_inverse_gauge F Fback M₀ N₀ Gback G R Rback c hc
      left right' baseInverse pairEq inverse
  apply slot_bridge_gauged_pair sourceU sourceV targetU targetV forward backward
    (c • F) (c⁻¹ • Fback) G Gback
    (Oracle.Transfer.projective_gauge_inverse F Fback c hc left) right Us Vs Ut Vt R Rback
  · simpa [Oracle.Transfer.between_projective_scale Fback F c hc] using sourceUEq
  · have scaled := Oracle.Transfer.between_projective_scale F Fback c⁻¹ (inv_ne_zero hc)
    rw [inv_inv] at scaled
    rw [scaled]
    exact sourceVEq
  · exact targetUEq
  · exact targetVEq
  · simpa [Matrix.smul_mul] using pairEq
  · simpa [Matrix.mul_smul] using back

end Holant.Oracle.Chart.Transfer.Along
