import Holant.ChannelFlagCutRootSlots
import Holant.ClassicalRouteUniformPower

/-! Every cut uses the same power and the same root order, even though
the positive trace multiplier and the physical cut multiplier vary. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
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

theorem uniform_cut_root {e : ℕ} (he : 0 < e) (hbound : ∀ j ≤ Fintype.card D, Six.Bound (Fin j) e)
    (t : ∀ u, Local.Directions (s.r.localDirections u))
    (x : s.Selection.Formal) (p : s.Selection.Schedule (fun _ => rfl) x x) {scale : ℕ} (hm : 0 < scale)
    (w : Pauli.Route.Periodic d.pool (s.Selection.edgePlacement x) (s.Selection.edgeSectors x)
      (p.rows d.valid (s.flat t)).relation scale) :
    let P := s.Selection.item x.1
    let E := uniformPower (Fintype.card D) scale e
    let l := E * Route.length (Fintype.card (D × D))
    ∃ (M : ∀ j, Channel.Op (SpaceAt (pointAt x j))) (δ : d.sites.Kept x.1 → ℝ),
      δ ∈ toral (d.sites.returnSet x.1) (s.r.Q x.1) ∧
      (∀ j, (s.Selection.Travel (s.r.updated s.adjusted t) (pointAt x j) (pointAt x j) (M j) ∧
        w.reference j = s.Selection.liftMap (M j)) ∨
        (w.reference j = Z (s.Selection.edgeSectors x j) (s.Selection.edgeSectors x j) ∧ M j = 1)) ∧
      ∀ j i, ∃ c : ℂ,c ≠ 0 ∧ ((s.diagonal x.1).phaseAt j i δ)^l = c •
        Function.update (fun k : P.L.I => (1 : Channel.Op (P.L.T j k))) x.2 ((M j)ᴴ ^ E) i := by
  let E := uniformPower (Fintype.card D) scale e
  let l := E * Route.length (Fintype.card (D × D))
  have hl : 0 < l := Nat.mul_pos (uniformPower_pos _ _ _) (Route.length_pos _)
  obtain ⟨M,n,δ,hn,hb,hδ,hM,hφ⟩ := s.cut_root_slot_powers he hl hbound t x p hm w
  obtain ⟨m,hm'⟩ := w.divides_uniformPower hm he hn (s.Selection.item x.1).size hb
  let φ := (m : ℝ) • δ
  have hφ' : φ ∈ toral (d.sites.returnSet x.1) (s.r.Q x.1) := Submodule.smul_mem _ _ hδ
  refine ⟨M,φ,hφ',hM,fun j i => ?_⟩
  obtain ⟨c,hc,h⟩ := hφ j i
  refine ⟨c^m,pow_ne_zero _ hc,?_⟩
  have e' : (s.diagonal x.1).phaseAt j i φ = ((s.diagonal x.1).phaseAt j i δ) ^ m := by
    rw [angleGate_power]
    change angleGate _ (Pauli.Slot.Toral.axis _ _ ((m : ℝ) • δ)) = _
    rw [map_smul]
  rw [e',← pow_mul,Nat.mul_comm m l,pow_mul,h,smul_pow]
  congr 1
  by_cases hi : i = x.2
  · subst i
    simp only [Function.update_self,← pow_mul,← hm']
  simp only [Function.update_of_ne hi,one_pow]

end Holant.Many.Restart.EmpiricalScan
