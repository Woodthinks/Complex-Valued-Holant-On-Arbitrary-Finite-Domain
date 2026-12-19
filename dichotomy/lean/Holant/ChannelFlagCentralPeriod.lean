import Holant.ChannelFlagToralPeriod

/-! A uniform power puts every allowed centralizing unitary in the
chosen torus, regardless of how its centralization was established. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Many.Restart

open Matrix Pauli Cook.Directed Channel Gauge Mixing
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus.System
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}

theorem Data.central_at_bound (d : Data v pin X) (r : d.sites.Toral)
    {p : Σ u, I u} {n : ℕ} (hb : Six.Bound (d.sites.Kept p) n)
    (M : Rot (d.sites.Kept p)) (hM : M.val ∈ d.sites.returnSet p)
    (hc : ∀ z ∈ toral (d.sites.returnSet p) (r.Q p), Commute M.val (realRotate (r.Q p) z)) :
    ∃ z ∈ toral (d.sites.returnSet p) (r.Q p), M.val ^ n = angleGate (r.Q p) z := by
  let L := localChoice r.T p.1
  have hQ : L.Reads p.2 (r.Q p) := r.frames.1 p.1 p.2
  exact L.centralizing_period p.2 hQ (d.admits p) hb M hM (by
    intro T hT
    obtain ⟨a,ha,hr⟩ := hQ.expand hT
    rw [← hr]
    exact hc a ha)

theorem Data.central_period (d : Data v pin X) (r : d.sites.Toral) :
    ∃ n : ℕ, 0 < n ∧ ∀ p (M : Rot (d.sites.Kept p)),
      M.val ∈ d.sites.returnSet p →
      (∀ z ∈ toral (d.sites.returnSet p) (r.Q p), Commute M.val (realRotate (r.Q p) z)) →
      ∃ z ∈ toral (d.sites.returnSet p) (r.Q p), M.val ^ n = angleGate (r.Q p) z := by
  obtain ⟨n,hn,hb⟩ := Six.uniform_bound (Fintype.card D)
  refine ⟨n,hn,fun p M hM hc => ?_⟩
  exact d.central_at_bound r (hb _ (d.sites.kept_le p)) M hM hc

end Holant.Many.Restart
