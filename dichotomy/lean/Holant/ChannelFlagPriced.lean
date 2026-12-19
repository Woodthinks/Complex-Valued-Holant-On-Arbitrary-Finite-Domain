import Holant.ChannelFlagMenu
import Holant.ChannelFlagRetention
import Holant.ChannelFlagMassAlgebra
import Holant.ChannelFlagDiagonal
import Holant.ChannelFlagLocalChange
import Holant.UniformChart
import Holant.PassageCover
import Holant.ClassicalProbeBound

/-!
# Good residue places for a whole finite palette

All bounds in this file depend on the alphabet, the arity bound, and
the finite scalar palette only. The occurrence-dependent phases are
handled as units on entire label tuples.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Channel.Filtration
open Descent Spectra Pauli
open scoped Classical
variable {k : Type} [Field k]

def coverSize (D : Type) [Fintype D] (b : ℕ) :=
  (max 2 b * (Fintype.card D * Fintype.card D)).factorial

structure Large (v : Place k) (D : Type) [Fintype D] [DecidableEq D]
    (b : ℕ) (M : Finset ℂ) : Prop where
  residue : ∀ (I : Type) [Fintype I] [DecidableEq I],
    Fintype.card I ≤ b → Local.Accept D I M v
  scans : Spectra.Good (ReplayOp.Good v)
    (Mass.scan (Sites.budget (Fintype.card D) b) (margins D b M))
  bound : coverSize D b < ringChar k

theorem large_exists (D : Type) [Fintype D] [DecidableEq D] (b : ℕ)
    {M : Finset ℂ} (hm : ∀ z ∈ M,IsAlgebraic ℚ z) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (v : Place k), N < ringChar k → Large v D b M := by
  obtain ⟨N,hN⟩ := Local.approve_all D b hm
  let m := Sites.budget (Fintype.card D) b
  obtain ⟨n,hn⟩ := ((margins_alg D b hm).scan m).good
    (Mass.scan_finite (margins_finite D b M) m)
  refine ⟨max N (max n (coverSize D b)),fun k _ v hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  exact ⟨(fun I _ _ hi => hN I hi k v h₁),hn k v (max_lt_iff.mp h₂).1,(max_lt_iff.mp h₂).2⟩

end Holant.Channel.Filtration

namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder
open Channel.Filtration Descent
open Channel.Filtration.Physical (Input edge)
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] {v : Place k}
    {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
    {d : Data v pin X} {p b : ℕ} {M : Finset ℂ}

/-- The complex choice of frames together with a compatible integral
chart. Its scalar normalization is retained for the final evaluator. -/
structure ChartEntry (d : Data v pin X) (p b : ℕ) (M : Finset ℂ) where
  r : d.sites.Toral
  c : W → ℂ
  nonzero : ∀ w,c w ≠ 0
  scales : ∏ w,c w = d.form.scale
  arity : ∀ w,Fintype.card (I w) ≤ b
  u : Many.Group C D
  preserves : Physical.Respects (r.refined pin) u
  unitary : ∀ c,Triangular.dot (u c) = 1
  a : Input ℂ D I
  live : ∀ w t,a w t ≠ 0
  orders : ∀ w t,∃ q,v.Has p (a w t) q
  cost : Weight.lift (costs v p (r.P pin) a) ∈ Weight.Pattern.variations r.values
  h : Input v.A D I
  dual : Input v.A D I
  opposite : ∀ w,complexify v dual w = Channel.Filtration.Local.adj (complexify v h w)
  represents : Physical.Multiple pin (r.refined pin) a (complexify v h)
    (Many.Local.act pin u (d.chartInput r c))
  phases : ∀ w, Channel.Filtration.Local.UnitPalette v M (r.labelsAt pin w) (complexify v h w)

namespace ChartEntry
open Channel.Filtration.Local
variable (m : ChartEntry d p b M)
theorem palette (w : W) : EntryPalette M (complexify v m.h w) := (m.phases w).entries

theorem uniform (w : W) (t : I w → D) :
    Uniform (m.r.labelsAt pin w) (part (m.r.labelsAt pin w) t (complexify v m.h w)) :=
  m.represents.uniform m.live m.preserves m.unitary w t
    (m.r.uniform_chart d.aligned d.valid m.c w t)

theorem determined (w : W) :
    Determined (m.r.labelsAt pin w) (complexify v m.h w) :=
  m.represents.determined m.live m.preserves w (m.r.determined_chart d.aligned m.c w)

theorem margins (w : W) (i : I w) :
    Spectra.In (Spectra.margins D b M)
      (Change.reduced (complexify v m.h w) (focus D i)) :=
  Spectra.margin_bound (m.arity w) (m.determined w) (m.uniform w) (m.palette w) i

theorem retain (hv : Large v D b M) :
    Physical.profiles pin (m.r.refined pin) (reduce v m.h) (reduce v m.dual) ∧
    (∀ w t, Physical.Supported pin (m.r.refined pin) (complexify v m.h) w t →
      Physical.Supported pin (m.r.refined pin) (reduce v m.h) w t) ∧
    ReplayOp.Realizes v (complexify v m.h) (reduce v m.h) (reduce v m.dual) := by
  exact Physical.transfer_at (fun w => hv.residue (I w) (m.arity w)) m.h m.dual m.opposite
    m.uniform m.phases

def answer : Input k D I :=
  fun w x => Descent.units v p m.a w (Physical.kind pin (m.r.refined pin) w x)
    * reduce v m.h w x

def menu [CharP k p] (hp : p.Prime) (hv : Large v D b M)
    (F : C → Controlled.Format D)
    (survey : Physical.Surveys pin F (reduce v m.h) (reduce v m.dual))
    (refined : ∀ c,(F c).Refines (m.r.refined pin c))
    (marked : ∀ c,ReplayOp.Marked (F c) (m.r.refined pin c))
    (replay : ReplayOp.Reports pin (m.r.refined pin) v F (complexify v m.h))
    {N : ℕ} (hn : max (Fintype.card D) N < p)
    (budget : Link.Form.Budget (Physical.combined pin F survey) N)
    {normal : Input k D I → Prop} (out : normal m.answer) : Menu p normal d where
  r := m.r
  c := m.c
  nonzero := m.nonzero
  scales := m.scales
  u := m.u
  preserves := m.preserves
  n := coverSize D b
  coprime := by
    have he : coverSize D b < p := (ringChar.eq k p) ▸ hv.bound
    exact (hp.coprime_iff_not_dvd.mpr (fun h => he.not_ge (Nat.le_of_dvd
      (Nat.factorial_pos _) h))).symm
  cover := m.r.cover (fun _ => rfl) d.aligned d.valid m.arity m.c
  a := m.a
  live := m.live
  orders := m.orders
  cost := m.cost
  h := m.h
  represents := m.represents
  retains := (m.retain hv).2.1
  certificate := ⟨F,complexify v m.h,reduce v m.dual,N,
    by rwa [ringChar.eq k p],survey,refined,marked,(m.retain hv).2.2,
    (m.retain hv).1,replay,budget⟩
  output := out

end ChartEntry
end Holant.Many.Restart
