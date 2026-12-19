import Holant.ChannelFlagWitness
import Holant.ChannelFlagSurveyBudget
import Holant.ChannelFlagValuedChart

/-!
# A complete chart from complex frames and a bound on unregistered paths

The paired chart fixes the weight labels before reduction. The same
sector ordering and the same pair endpoints provide the compatible
residue presentation and its integral witnesses.
-/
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

def columns (q : Σ s,I s) :=
  Sites.matrixAtPort pin m.u q * d.sites.codeMatrix q * (d.sites.rotated m.r.Q q)ᴴ

abbrev Replayed (W' : d.sites.Selection) :=
  W'.ReplayedAt (d.sites.observers (m.r.updated m.w m.t) (Sites.budget (Fintype.card D) b)
    (Spectra.actual (m.r.updated m.w m.t)) (ReplayOp.position D)) (ReplayOp.position D)
    (m.r.updated m.w m.t)

abbrev Plans (W' : d.sites.Selection) :=
  Spin.PlacementData W' pin m.columns (m.r.refined pin)

abbrev opposite := fun s => Channel.Filtration.Local.adj (m.table s)

variable {m}
structure Faced (m : Fitted d b M) (N : ℕ) where
  R : d.sites.Selection
  replayed : m.Replayed R
  B : m.Plans R
  S : Physical.Surveys pin (fun c => (B c).data) m.table m.opposite
  cohesive : Surveys.Cohesive S
  budget : Link.Form.Budget (Physical.combined pin (fun c => (B c).data) S) N

namespace Faced
variable {N : ℕ} (G : m.Faced N) [CharP k p] (hp : p.Prime)
    (hr : v.Rational p) (hm : Channel.Filtration.Local.Admissible v M)
    (hv : Large v D b M)

abbrev Reduced := Surveys.Reduced (v := v) (f := (m.entry hp hr hm).h)
  (d := (m.entry hp hr hm).dual) G.S

include hv in
theorem lifts : Nonempty (G.Reduced hp hr hm) :=
  Surveys.available (v := v) (f := (m.entry hp hr hm).h) (d := (m.entry hp hr hm).dual)
    G.S hv m.arity (m.entry hp hr hm).opposite (m.entry hp hr hm).palette G.cohesive

include hp hr hm hv in
theorem reports : Reports pin (m.r.refined pin) v (fun c => (G.B c).data) m.table := by
  exact (m.entry hp hr hm).reports hv G.B m.w m.t G.replayed (fun _ _ => 1)
    (by simp) (by simp [Good]) (by intro s x; exact (one_mul _).symm)

def menu (g : G.Reduced hp hr hm) (hn : max (Fintype.card D) N < p)
    {normal : Input k D I → Prop} (out : normal (m.entry hp hr hm).answer) :
    Menu p normal d :=
  (m.entry hp hr hm).menu hp hv (fun c => (G.B c).data)
    (Surveys.take (v := v) (f := (m.entry hp hr hm).h) (d := (m.entry hp hr hm).dual) G.S g) (fun c => (G.B c).refined) (fun c => (G.B c).marked)
    (G.reports hp hr hm hv) hn (Surveys.budget (v := v) (f := (m.entry hp hr hm).h)
      (d := (m.entry hp hr hm).dual) G.S g G.budget) out

end Faced
end Holant.Many.Restart.Fitted
