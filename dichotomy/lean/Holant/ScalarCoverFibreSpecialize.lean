import Holant.ScalarCoverFibreLift

/-! A unit cover preserves support under specialization. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Channel.Filtration Pauli.Sites.Selection.Plan.Viewed
open Channel.Filtration.Physical (Input)
open Oracle.Chart
open scoped Classical

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  {I : W → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M) (t : ∀ u,Local.Directions (s.r.localDirections u))
  {L : Set ℂ} (book : ∀ u, Book P.slots (s.r.updated s.adjusted t) L u)
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ u, Occupied s.Selection (s.r.updated s.adjusted t) u)

private theorem support_of_unit {K : Type} [Field K] (place : Descent.Place K)
    {t : ℂ} {y : K} (lift : ∃ z : place.A, place.A.subtype z = t ∧ place.reduce z = y)
    (unit : t ≠ 0 → place.A.valuation t = 1) : y ≠ 0 ↔ t ≠ 0 := by
  obtain ⟨z, rfl, rfl⟩ := lift
  constructor
  · exact fun nz zero => nz (by rw [show z = 0 from Subtype.ext zero, map_zero])
  · exact fun nz => (place.unit_iff z).mpr (unit nz)

shared_theorem phaseFree_cover_lift
    (h : ∀ q e, (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e true
      (x (edge e q) ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e true)) =
      (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e false
        (x q ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e false)))
    (T : ∀ u, CoverBlock (A:=s.diagonal) (F:=P.slots) x u)
    {Γ : P.viewed.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
    (Q : ∀ e : P.viewed.KeptWire edge x, Γ e → Relay.Label (P.viewed.axisCarrier x e.val) k)
    (rows : IntegralRows v book x T) :=
  let pair := P.plan.view_paired rfl (fun _ => rfl) s.dual P.opposite s.adjusted t
  apply_raw% (P.viewed.solverFibre_specializes_with_completion edge x)
    h d.aligned T k (inferInstance : Field k) v L book Γ
    (inferInstance : ∀ e,Fintype (Γ e)) Q rows pair.choose pair.choose_spec

private abbrev occupation_unit (units : P.UnitCover t book)
    (h : ∀ q e, (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e true
      (x (edge e q) ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e true)) =
      (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e false
        (x q ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e false))) :=
  @units Ω (inferInstance : Fintype Ω) (fun a b => Classical.propDecidable (a = b))
    (inferInstance : Nonempty Ω) edge x h

/- For a book satisfying the unit condition the numerical solver and
the original phase-free cover vanish on exactly the same occupations. -/
shared_theorem unitCover_solverFibre_support (units : P.UnitCover t book)
    (h : ∀ q e, (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e true
      (x (edge e q) ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e true)) =
      (P.viewed.branchNetwork (s.r.updated s.adjusted t)).label e false
        (x q ((P.viewed.branchNetwork (s.r.updated s.adjusted t)).site e false)))
    (T : ∀ u, CoverBlock (A:=s.diagonal) (F:=P.slots) x u)
    {Γ : P.viewed.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
    (Q : ∀ e : P.viewed.KeptWire edge x, Γ e → Relay.Label (P.viewed.axisCarrier x e.val) k)
    (rows : IntegralRows v book x T) :=
  let lift := (apply_raw% (P.phaseFree_cover_lift t book edge x)
    h T Γ (inferInstance : ∀ e,Fintype (Γ e)) Q rows)
  apply_raw% (support_of_unit v lift) (P.occupation_unit t book edge x units h)

end Holant.Many.Restart.EmpiricalScan.Placed
