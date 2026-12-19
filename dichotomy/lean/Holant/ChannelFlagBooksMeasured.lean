import Holant.ChannelFlagBooksMetric
import Holant.EmpiricalReplay

/-! Use the empirical mass menu at the original bias. The corrected ket
may have different one-port spectra, but retains the same support. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)
variable {Z : Set ℂ} {n : ℕ} (w t z : ∀ v,Directions (r.localDirections v))
  (v : V) (a : W.LabelsAt v)
  (H : Holant.Pauli.Physical S)


variable (hf : N.Prepared (fun v => r.expanded (w v)) n Z)

include H hf in
theorem twisted :
    N.Prepared (r.updated w t) n Z where
  available u := (r.phased_available (w u) (t u) H).source
  supports u i := by
    rw [Toral.updated,r.rotatedInput_rho _ _ H]
    exact hf.supports u i
  spectra u i := by
    rw [Toral.updated,r.rotatedInput_rho _ _ H]
    exact hf.spectra u i
  arity := hf.arity
  width := hf.width
  slots := hf.slots
  volume := hf.volume
  square := hf.square

include H hf in
theorem twisted_at :
    N.Prepared (r.updated z t) n Set.univ where
  available u := (r.phased_available (z u) (t u) H).source
  supports u i := by
    rw [Toral.updated,r.rotatedInput_rho _ _ H]
    exact r.expanded_support (z u) i
  spectra _ _ _ _ _ := Set.mem_univ _
  arity := hf.arity
  width := hf.width
  slots := hf.slots
  volume := hf.volume
  square := hf.square

omit [DecidableEq D] in
theorem normalized_fitted (hw : r.fitted (w v)) : NormOne (r.updated w t v) := by
  exact (magnitude_iso _ (kron_iso (N.maps v) (N.included v).iso) (r.phased (w v) (t v))).trans
    (r.phased_norm (w v) (t v) hw)

include H hf in
theorem fitted_mass (hw : r.fitted (w v)) :
    magnitude (Plan.Viewed.ket F (r.updated w t) v a) ∈ massList Z n :=
  measured_mass v a H (twisted w t H hf) (normalized_fitted w t v hw)

end Holant.Pauli.Sites.Selection
