import Holant.ChannelFlagNumberedRegisterFit
import Holant.ChannelFlagRegisteredChartUnits
import Holant.ScalarRegisteredBookTest
import Holant.ScalarWeylContractionUnits

/-! Pairing the calibrated head Weyl chart with its opposite supplies
a valuation-unit test for the actual registered cover sum. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu} (P : s.Placed M)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ u, Occupied s.Selection f u)
  (h : ∀ q e, (P.viewed.branchNetwork f).label e true
    (x (edge e q) ((P.viewed.branchNetwork f).site e true)) =
      (P.viewed.branchNetwork f).label e false (x q ((P.viewed.branchNetwork f).site e false)))
  (avail : ∀ u, Assembly.Available (d.sites.P u) d.pool (f u))
  (T : ∀ u, CoverBlock (A:=s.diagonal) (F:=P.slots) x u)
  {nv ne : ℕ} {shape : Fin nv → ℕ}
  (sites : Fin nv ≃ Ω × W) (positions : ∀ a, Fin (shape a) ≃ ↥(Plan.Viewed.retained x (sites a)))
  (wires : P.viewed.KeptWire edge x ≃ Fin ne)

include avail sites positions wires in
theorem registered_cover_unit
    (A : ∀ u (hu : s.Selection.witnessed u), AlgebraicChart (Fintype.card D) (P.rowRegister u hu))
    {L : FiniteForm.Menu}
    (hA : ∀ u hu i, pack (A u hu).U (A u hu).V (A u hu).P.val i ∈ L.values)
    (hL : v.Avoids (L.values ∪ L.conjugate.values))
    (hcard : ∀ n : ℕ, 0 < n → n ≤ Fintype.card D → (n : k) ≠ 0)
    (reg : KeptTable x)
    (hshape : ∀ u, ∃ c : ℂ, c ≠ 0 ∧ reg u = c • Book.residualRow (x u.1 u.2) (T u))
    (hunit : ∀ u a, reg u a ≠ 0 →
      v.A.valuation (reg u a) = 1 ∧ v.A.valuation (star (reg u a)) = 1)
    (hlive : P.viewed.keptSum edge x h d.aligned reg ≠ 0) :
    v.A.valuation (P.viewed.keptSum edge x h d.aligned reg) = 1 ∧
      v.A.valuation (star (P.viewed.keptSum edge x h d.aligned reg)) = 1 := by
  let w := P.viewed.registeredWiring edge x h d.aligned sites positions wires
  let row := P.viewed.registeredKet edge x h d.aligned sites positions wires reg
  let origin (e : Fin ne) := P.coverHead edge x (wires.symm e)
  let marked (e : Fin ne) := P.coverHeadWitness edge x h avail (wires.symm e)
  let chart (e : Fin ne) := A (origin e) (marked e)
  let _ : ∀ e : Fin ne, Fintype (chart e).G := fun e => (chart e).finiteG
  let _ : ∀ e : Fin ne, DecidableEq (chart e).G := fun e => (chart e).eqG
  let _ : ∀ e : Fin ne, AddCommGroup (chart e).G := fun e => (chart e).groupG
  let _ : ∀ e : Fin ne, Fintype (chart e).B := fun e => (chart e).finiteB
  let _ : ∀ e : Fin ne, AddCommGroup (chart e).B := fun e => (chart e).groupB
  let Q (e : Fin ne) := P.rowRegister (origin e) (marked e)
  let J : s.Selection.Registering := fun p => (P.charts p).F
  have hLocal (a : Fin nv) : ∃ g, ProductTest (Quadratic.Mixed.WeylNetwork.resolution w Q a) (row a) g ∧
      g ⬝ᵥ row a = 1 := by
    let u := sites a
    obtain ⟨g,hg,hn⟩ :=
      Book.retained_product_test (x u.1 u.2) (T u) J d.valid avail (hshape u)
    let slot := P.viewed.registeredSlot edge x h d.aligned sites positions wires a
    let equiv := P.viewed.registeredRowsEquiv edge x h d.aligned sites positions wires a
    have hr : row a = reg u ∘ equiv.symm := by
      funext t
      exact congrArg (reg u) (P.viewed.registeredRead_equiv edge x h d.aligned sites positions wires a t)
    rw [hr]
    refine ⟨g ∘ equiv.symm,?_,?_⟩
    · apply hg.pad (positions a) slot
      intro j l
      obtain ⟨m,hm⟩ := P.numbered_register_fit edge x h avail sites positions wires a j l
      exact .inr ⟨m,hm⟩
    · exact (Oracle.Chart.Weyl.reindexed_dot equiv (reg u) g).trans hn
  choose g hg hn using hLocal
  rw [P.viewed.kept_sum_eq_eval edge x h d.aligned sites positions wires reg] at hlive ⊢
  exact Quadratic.Mixed.WeylNetwork.contraction_units w v (fun e => (chart e).coord)
    (fun e => ((chart e).integral_entries v (hA (origin e) (marked e)) hL).1)
    (fun e => ((chart e).integral_entries v (hA (origin e) (marked e)) hL).2.1)
    (fun e => hcard _ Fintype.card_pos (chart e).sizeG) hn hg
    (fun a y hy => hunit (sites a) (P.viewed.registeredRead edge x h d.aligned sites positions wires a y) hy)
    hlive

end Holant.Many.Restart.EmpiricalScan.Placed
