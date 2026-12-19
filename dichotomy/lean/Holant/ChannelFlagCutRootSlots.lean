import Holant.ChannelFlagToralCutReturn
import Holant.ClassicalRoutePhaseFactors

/-! The physical toral root at a cut has the designated projective
reference powers. The same root order kills its spectator actions. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan

open Matrix Pauli Cook.Directed Channel Gauge Mixing Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Route Pauli.Slot.Toral
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} (s : EmpiricalScan d b)

theorem cut_root_slot_powers {e l : ℕ} (he : 0 < e) (hl : 0 < l)
    (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e)
    (t : ∀ u, Local.Directions (s.r.localDirections u))
    (x : s.Selection.Formal) (p : s.Selection.Schedule (fun _ => rfl) x x) {scale : ℕ} (hm : 0 < scale)
    (w : Pauli.Route.Periodic d.pool (s.Selection.edgePlacement x) (s.Selection.edgeSectors x)
      (p.rows d.valid (s.flat t)).relation scale) :
    let P := s.Selection.item x.1
    ∃ (M : ∀ j, Channel.Op (SpaceAt (pointAt x j))) (n : ℕ) (δ : d.sites.Kept x.1 → ℝ),
      0 < n ∧ n ≤ Fintype.card (D × D) ^ Fintype.card P.J ∧
      δ ∈ toral (d.sites.returnSet x.1) (s.r.Q x.1) ∧
      (∀ j, (s.Selection.Travel (s.r.updated s.adjusted t) (pointAt x j) (pointAt x j) (M j) ∧
        w.reference j = s.Selection.liftMap (M j)) ∨
        (w.reference j = Z (s.Selection.edgeSectors x j) (s.Selection.edgeSectors x j) ∧ M j = 1)) ∧
      ∀ j i, ∃ c : ℂ,c ≠ 0 ∧ ((s.diagonal x.1).phaseAt j i δ)^l = c •
        Function.update (fun k : P.L.I => (1 : Channel.Op (P.L.T j k))) x.2
          ((M j)ᴴ ^ (w.power*n*(Fintype.card D).factorial*e)) i := by
  obtain ⟨M,n,hn,hb,hM,R,δ,hδ,hcut,z,hz,hEq⟩ := s.toral_cut_root hbound t x p hm w hl
  let P := s.Selection.item x.1
  let U := d.sites.inclusion x.1
  let V := P.L.position x.2
  let k := (Fintype.card D).factorial
  let B := fun j => (M j)ᴴ ^ (w.power*n*k)
  let A := fun j => Slot.action (V j) (B j)
  have hi : Uᴴ * U = 1 := (d.sites.oriented x.1).iso
  have hv (j : P.J) : (V j)ᴴ * V j = 1 := P.L.position_iso x.2 j
  have hE (j : P.J) : Slot.action (V j) 1 = P.E j := (Slot.action_one _).trans (P.L.position_range x.2 j)
  have hL (j : P.J) : P.E j * A j = A j := by
    rw [← hE j,show A j = Slot.action (V j) (B j) from rfl,Slot.action_mul (hv j),Matrix.one_mul]
  have hR (j : P.J) : A j * P.E j = A j := by
    rw [← hE j,show A j = Slot.action (V j) (B j) from rfl,Slot.action_mul (hv j),Matrix.mul_one]
  let θ := (l : ℝ) • δ
  have hθ : θ ∈ toral (d.sites.returnSet x.1) (s.r.Q x.1) := Submodule.smul_mem _ _ hδ
  have hPower : Channel.expand U (angleGate (s.r.Q x.1) θ) =
      ∑ j, z j ^ e • Slot.action (V j) (B j ^ e) := by
    rw [← angleGate_power, hcut]
    have e' : Channel.expand U (R.val ^ e) = (Channel.expand U R.val)^e := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      exact (expand_pow hi _ _).symm
    rw [e',show Channel.expand U R.val = ∑ j, z j • A j from hEq,block_power P.panel.sectors hL hR he]
    simp only [A,Slot.action_pow_pos (hv _) _ he]; rfl
  have hN (j : P.J) : B j ^ e ≠ 0 := by
    have ht : s.Selection.Travel (s.r.updated s.adjusted t) (pointAt x j) (pointAt x j) (M j) := by
      rcases hM j with ⟨h,_⟩|⟨_,h⟩
      · exact h
      rw [h]
      exact .refl _
    have hp : Proportional (B j ^ e) := (((ht.proportional (s.flat t)).adjoint).pow _).pow _
    let q : SpaceAt (pointAt x j) := Classical.arbitrary _
    obtain ⟨i,h⟩ := hp.column_live q
    exact fun hz => h (by rw [hz]; rfl)
  refine ⟨M,n,δ,hn,hb,hδ,hM,fun j i => ?_⟩
  obtain ⟨c,hc,h⟩ := (s.diagonal x.1).phase_factor_lines d.valid x.2 (fun j => B j ^ e) hN
    hθ (fun j => z j ^ e) (fun j => pow_ne_zero _ (hz j)) hPower j i
  refine ⟨c,hc,?_⟩
  change angleGate _ (Pauli.Slot.Toral.axis _ _ δ) ^ l = _
  rw [angleGate_power,← map_smul]
  exact h.trans (by simp only [B,← pow_mul]; rfl)

end Holant.Many.Restart.EmpiricalScan
