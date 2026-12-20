import Holant.ChannelFlagRegisteredCoverUnits
import Holant.ScalarCoverBookUnits

/-! The actual phase-free book contraction is a unit on every nonzero
compatible cover, once the common Weyl palette and the original
unregistered projective period have been fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.Placed
open Matrix Pauli Cook.Directed Channel Gauge Channel.Filtration
open Channel.Filtration.Physical (Input)
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open PhaseFlow.Palette
open scoped Classical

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

include h avail in
theorem phaseFree_cover_unit {L : Set ℂ} (book : ∀ u, Book P.slots f L u)
    (hU : ∀ e, P.viewed.U (pin.symm (e,true)) = (P.viewed.U (pin.symm (e,false)))ᴴᵀ)
    (complete : s.Selection.CompleteAt f) (normal : s.Selection.Normalized f s.diagonal P.slots)
    (A : ∀ u (hu : s.Selection.witnessed u), AlgebraicChart (Fintype.card D) (P.rowRegister u hu))
    {R : FiniteForm.Menu}
    (hA : ∀ u hu i, pack (A u hu).U (A u hu).V (A u hu).P.val i ∈ R.values)
    (hR : v.Avoids (R.values ∪ R.conjugate.values))
    (hcard : ∀ n : ℕ, 0 < n → n ≤ Fintype.card D → (n : k) ≠ 0)
    {e : ℕ} (he : 0 < e) (hp : s.Selection.Period f e)
    (hEx : v.Avoids (coverUnitExclusions L (Fintype.card D) he)) :
    let z := trace (Many.Local.tensor (Many.Local.liftPin pin edge)
      (fun u => (book u.2).phaseFree (x u.1 u.2)))
    z ≠ 0 → v.A.valuation z = 1 ∧ v.A.valuation (star z) = 1 := by
  let T := Classical.choice (coverBlocks_exists (A:=s.diagonal) x book d.valid avail complete normal)
  apply P.viewed.cover_phaseFree_unit edge x h d.aligned P.opposite T v he hp book hU
    (fun z hz => hEx z (.inl (.inl hz))) (fun z hz => hEx z (.inl (.inr hz))) (fun z hz => hEx z (.inr hz))
  intro reg hshape hunit _ hlive
  let sites := (Fintype.equivFin (Ω × W)).symm
  let positions (a : Fin (Fintype.card (Ω × W))) :=
    (Fintype.equivFin ↥(Plan.Viewed.retained x (sites a))).symm
  let wires := Fintype.equivFin (P.viewed.KeptWire edge x)
  exact P.registered_cover_unit edge x h avail T sites positions wires A hA hR hcard reg hshape hunit hlive

end Holant.Many.Restart.EmpiricalScan.Placed
