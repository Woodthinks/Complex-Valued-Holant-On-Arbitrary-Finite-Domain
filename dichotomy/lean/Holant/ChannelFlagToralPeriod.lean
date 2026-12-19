import Holant.SixData
import Holant.ClassicalRouteMarkPower

/-! The empirical toral data supplies a common exponent for every
occupied incidence. A physical unitary that permutes its finite weight
marks has that power in the torus of the original fitted coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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

theorem Data.mark_period (d : Data v pin X) (r : d.sites.Toral) :
    ∃ n : ℕ, 0 < n ∧ ∀ p (M : Rot (d.sites.Kept p)),
      M.val ∈ d.sites.returnSet p →
      ∀ σ : Equiv.Perm D,
        (∀ x y, ((r.Q p).valᴴ * M.val * (r.Q p).val) x y ≠ 0 →
          r.a p x = σ (r.a p y)) →
        ∃ z ∈ toral (d.sites.returnSet p) (r.Q p),
          M.val ^ n = angleGate (r.Q p) z := by
  obtain ⟨m,hm,hb⟩ := Six.uniform_bound (Fintype.card D)
  let n := (Fintype.card D).factorial
  refine ⟨n*m,Nat.mul_pos (Nat.factorial_pos _) hm,fun p M hM σ hs => ?_⟩
  have hc (z : d.sites.Kept p → ℝ) (hz : z ∈ toral (d.sites.returnSet p) (r.Q p)) :
      Commute (M.val ^ n) (realRotate (r.Q p) z) := by
    let u : D → ℝ := fun a =>
      if ha : ∃ x, r.a p x = a then z ha.choose else 0
    have h : u ∘ r.a p = z := by
      funext x
      have he : ∃ y, r.a p y = r.a p x := ⟨x,rfl⟩
      exact (dite_eq_left he).trans (((r.names.names p he.choose x).mp he.choose_spec) z hz)
    rw [← h]
    exact Pauli.Route.in_frame_mark_power (r.Q p) (r.a p) σ M.val hs u
  let L := localChoice r.T p.1
  have hQ : L.Reads p.2 (r.Q p) := r.frames.1 p.1 p.2
  have hR := d.admits p
  have eq : (M ^ n).val = M.val ^ n := by simp
  have hpow : (M ^ n).val ∈ d.sites.returnSet p := eq.symm ▸ hR.power hM n
  obtain ⟨z,hz,he⟩ := L.centralizing_period p.2 hQ hR
    (hb _ (d.sites.kept_le p)) (M ^ n) hpow (by
      intro T hT
      obtain ⟨a,ha,hr⟩ := hQ.expand hT
      rw [eq,← hr]
      exact hc a ha)
  exact ⟨z,hz,by rw [pow_mul,← eq,he]⟩

end Holant.Many.Restart
