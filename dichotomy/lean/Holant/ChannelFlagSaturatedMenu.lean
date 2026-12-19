import Holant.ChannelFlagWitnessMenu
import Holant.ChannelFlagSaturatedChart
import Holant.ChannelFlagSaturatedFormula
import Holant.ChannelFlagGaussMenus

/-! A normalized chart may be certified by a scan of the empirical fit before
taking fourth-root corrections and before choosing the toral phases. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
noncomputable section
namespace Holant.Many.Restart.Fitted
open Matrix Finset Pauli Cook.Directed
open scoped Classical
open Channel.Filtration Descent Channel.Filtration.ReplayOp
open Channel.Filtration.Physical (Input Surveys)
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {p b : ℕ} {M : Finset ℂ} (m : Fitted d b M)



structure Observed (R : d.sites.Selection) (n : ℕ) (Z : Set ℂ) where
  w : ∀ v,Channel.Filtration.Local.Directions (m.r.localDirections v)
  z : ∀ v,Channel.Filtration.Local.Directions (m.r.localDirections v)
  fit : m.w = fun v => m.r.adjust (w v) (z v)
  finite : ∀ v i x,(Real.exp ((z v i).val (m.r.a ⟨v,i⟩ x)) : ℂ) ∈ Z
  replayed : R.Scanned (d.sites.observers (fun v => m.r.expanded (w v)) n Z
    (ReplayOp.position D)) (ReplayOp.position D)

namespace Observed
variable {m} {R : d.sites.Selection} {n : ℕ} {Z : Set ℂ} (G : m.Observed R n Z)
    [CharP k p] (hp : p.Prime) (hr : v.Rational p) (hm : Channel.Filtration.Local.Admissible v M)
    (hs : v.Avoids (Mass.scan n Z))
include G hp hr hm hs

theorem reports (B : m.Plans R) :
    Reports pin (m.r.refined pin) v (fun c => (B c).data) m.table := by
  refine (m.entry hp hr hm).reports_saturated B G.w m.t G.replayed hs
    (m.r.quarterFactor G.z Z) ?_ ?_
  · exact m.r.quarterFactor_good G.z v (fun x hx => hs x (.inl (.inl hx)))
  change Physical.Multiple pin (m.r.refined pin) (m.r.quarterFactor G.z Z) m.table
    (Local.act pin m.u (d.sites.pad (m.r.coordinatesAt G.w m.t)))
  rw [table,G.fit]
  exact (m.r.quarter_chart G.z G.w m.t d.aligned G.finite).act m.preserves

omit hs G in
theorem lifts (B : m.Plans R) (Y : Physical.Surveys pin (fun c => (B c).data) m.table m.opposite)
    (h : Surveys.Cohesive Y) (hv : Large v D b M) :
    Nonempty (Surveys.Reduced (v := v) (f := (m.entry hp hr hm).h)
      (d := (m.entry hp hr hm).dual) Y) :=
  Surveys.available (v := v) (f := (m.entry hp hr hm).h) (d := (m.entry hp hr hm).dual)
    Y hv m.arity (m.entry hp hr hm).opposite (m.entry hp hr hm).palette h

def menu (G : m.Observed R n Z) (hs : v.Avoids (Mass.scan n Z)) (hv : Large v D b M)
    (B : m.Plans R) (Y : Physical.Surveys pin (fun c => (B c).data) m.table m.opposite)
    (g : Surveys.Reduced (v := v) (f := (m.entry hp hr hm).h)
      (d := (m.entry hp hr hm).dual) Y)
    {N : ℕ} (hb : Link.Form.Budget (Physical.combined pin (fun c => (B c).data) Y) N)
    (hn : max (Fintype.card D) N < p)
    {normal : Input k D I → Prop} (out : normal (m.entry hp hr hm).answer) :
    Menu p normal d :=
  (m.entry hp hr hm).menu hp hv (fun c => (B c).data)
    (Surveys.take (v := v) (f := (m.entry hp hr hm).h) (d := (m.entry hp hr hm).dual) Y g)
    (fun c => (B c).refined) (fun c => (B c).marked) (G.reports hp hr hm hs B) hn
    (Surveys.budget (v := v) (f := (m.entry hp hr hm).h) (d := (m.entry hp hr hm).dual)
      Y g hb) out

end Observed
end Holant.Many.Restart.Fitted
