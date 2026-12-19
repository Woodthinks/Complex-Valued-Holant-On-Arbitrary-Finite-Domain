import Holant.ChannelFlagCentralPeriod
import Holant.ChannelFlagEmpiricalPeriod
import Holant.ClassicalRouteCentralReference

/-! A passing empirical scan supplies a toral root of the actual unitary
return at any closed formal cut. The centralizing power is fixed before
choosing the incidence, schedule, or local phases. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel

open Matrix Gauge Corners Mixing
open scoped Classical

private theorem angleUnit_nat_mul (x : ℝ) (n : ℕ) : angleUnit ((n : ℝ) * x) = angleUnit x ^ n := by
  simp only [angleUnit,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem angleGate_power {X : Type} [Fintype X] [DecidableEq X]
    (U : Rot X) (a : X → ℝ) (n : ℕ) : angleGate U a ^ n = angleGate U ((n : ℝ) • a) := by
  rw [angleGate,angleGate,Six.diagonal_power]
  exact congrArg (rotateDiagonal U) (funext fun x => (angleUnit_nat_mul (a x) n).symm)

theorem angleGate_root {X : Type} [Fintype X] [DecidableEq X] {S : Set (Op X)}
    (U : Rot X) {a : X → ℝ} (ha : a ∈ toral S U) {n : ℕ} (hn : 0 < n) :
    ∃ b ∈ toral S U, angleGate U b ^ n = angleGate U a := by
  let b := (n : ℝ)⁻¹ • a
  refine ⟨b,Submodule.smul_mem _ _ ha,?_⟩
  rw [angleGate,angleGate,Six.diagonal_power]
  apply congrArg (rotateDiagonal U)
  funext x
  change angleUnit (b x) ^ n = angleUnit (a x)
  rw [← angleUnit_nat_mul]
  change angleUnit ((n : ℝ) * ((n : ℝ)⁻¹ * a x)) = angleUnit (a x)
  rw [← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),one_mul]

end Holant.Channel

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

theorem toral_cut_root {e : ℕ} (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e)
    (t : ∀ u, Local.Directions (s.r.localDirections u))
    (x : s.Selection.Formal) (p : s.Selection.Schedule (fun _ => rfl) x x) {scale : ℕ} (hm : 0 < scale)
    (w : Pauli.Route.Periodic d.pool (s.Selection.edgePlacement x) (s.Selection.edgeSectors x)
      (p.rows d.valid (s.flat t)).relation scale) {l : ℕ} (hl : 0 < l) :
    ∃ (M : ∀ j, Channel.Op (SpaceAt (pointAt x j))) (n : ℕ),
      0 < n ∧ n ≤ Fintype.card (D × D) ^ Fintype.card (s.Selection.item x.1).J ∧
      (∀ j, (s.Selection.Travel (s.r.updated s.adjusted t) (pointAt x j) (pointAt x j) (M j) ∧
        w.reference j = s.Selection.liftMap (M j)) ∨
        (w.reference j = Z (s.Selection.edgeSectors x j) (s.Selection.edgeSectors x j) ∧ M j = 1)) ∧
      ∃ (R : Rot (d.sites.Kept x.1)) (δ : d.sites.Kept x.1 → ℝ),
        δ ∈ toral (d.sites.returnSet x.1) (s.r.Q x.1) ∧
        angleGate (s.r.Q x.1) δ ^ l = R.val ^ e ∧
        ∃ z : (s.Selection.item x.1).J → ℂ, (∀ j, z j ≠ 0) ∧
          Channel.expand (d.sites.inclusion x.1) R.val = ∑ j, z j •
            Slot.action ((s.Selection.item x.1).L.position x.2 j)
              ((M j)ᴴ ^ (w.power*n*(Fintype.card D).factorial)) := by
  obtain ⟨M,n,hn,hb,hM,R,hR,hcentral,z,hz,hEq⟩ :=
    p.central_reference d.valid s.adjusted t s.dual (s.flat t) hm w
  obtain ⟨θ,hθ,heq⟩ := d.central_at_bound s.r (hbound _ (d.sites.kept_le x.1)) R hR hcentral
  obtain ⟨δ,hδ,hδe⟩ := angleGate_root (s.r.Q x.1) hθ hl
  exact ⟨M,n,hn,hb,hM,R,δ,hδ,hδe.trans heq.symm,z,hz,hEq⟩

end Holant.Many.Restart.EmpiricalScan
