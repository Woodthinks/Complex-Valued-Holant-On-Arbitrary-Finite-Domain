import Holant.SixAdmits
import Holant.SixMenu
import Holant.EmpiricalPrepare
import Holant.ChannelFlagRecursive

/-! Uniform spectral data at every recursive restart. The allowed
directions and the list of fitted eigenvalues depend only on the
state space and the arity bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart
open Matrix Finset Pauli Cook.Directed Channel.Filtration
open Physical (Input)
open scoped Classical MatrixOrder ComplexOrder
variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    {I : W → Type} {pin : (Σ u,I u) ≃ C × Bool}
    {k : Type} [Field k] {v : Descent.Place k}
    [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    {X : Input v.A D I} (d : Data v pin X)


def spectra (D : Type) [Fintype D] (b : ℕ) :=
  Weight.Empirical.list (Six.menu D (Fintype.card D)) (Fintype.card D) (Fintype.card D ^ b)

omit [DecidableEq D] [Nonempty D] in
theorem spectra_finite (b : ℕ) : (spectra D b).Finite :=
  Weight.Empirical.finite_list (Six.finite_menu D _) _ _

namespace Data

theorem admits (p : Σ u,I u) : Six.Admits (d.sites.returnSet p) := by
  refine d.complete.admits d.valid (P := d.sites.position p) ?_
    (d.sites.oriented p).iso (d.sites.oriented p).gate
  intro c
  exact Fintype.card_subtype_le (fun _ : (root C).port c => (pin p).1 = c)

theorem directions (r : d.sites.Toral) (p : Σ u,I u) :
    r.directions p ∈ Six.menu D (Fintype.card D) :=
  Six.occurs D (d.admits p) (d.sites.oriented p).bound (r.Q p) (r.a p)
    (r.directions p) (fun _ => Iff.rfl)

theorem empirical (r : d.sites.Toral) {b : ℕ} (hb : ∀ u, Fintype.card (I u) ≤ b) :
    ∃ w : ∀ u, Local.Directions (r.localDirections u), (∀ u, r.fitted (w u)) ∧
      d.sites.Prepared (fun u => r.expanded (w u)) (Sites.budget (Fintype.card D) b)
        (spectra D b) :=
  r.preparation d.valid (d.directions r) hb

end Data
end Holant.Many.Restart
