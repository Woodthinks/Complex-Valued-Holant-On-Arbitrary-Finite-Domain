import Holant.ClassicalCatalogAgreement
import Holant.ClassicalRouteCatalogTransport
import Holant.ClassicalPinnedResidue

/-! Compare a line label with the physical choice at one endpoint in the
full pinned catalogue, leaving the other line and prefix letters free. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Routing.Panel
open Pauli Pauli.Display ClassicalSum Cook.Directed
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq Pauli.Route.sumFintype

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {w : ℕ} (P : Panel w)
  (U : Catalog S P.physicalLetters) (V : Catalog S P.lineLetters) (W : Catalog S P.prefixLetters)
  (H : Pauli.Physical S) {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)

theorem line_agreement (i : P.lines.I) (j : P.inputs.I)
    (tag : P.lineLetters i → P.physicalLetters j)
    (read : Reads S (V.P i) (V.E i) (U.P j) (U.E j) tag)
    (T : Set P.row) (test : ∀ x,x ∈ T ↔ tag (Layout.lines x i) = Layout.physical x j) :
    ((P.sharedFamily U V W H).integral φ).Realizes ρ
      (Layout.sorts P.U.sort P.V.sort P.W.sort) T := by
  apply ((P.sharedCatalog U V W).family H).realizes_in_withPins φ ρ
  exact (P.sharedCatalog U V W).realizes_agreement_at H
    (Layout.sorts P.U.sort P.V.sort P.W.sort) (.inr (.inl i)) (.inl j) φ ρ tag read T test

end Holant.Oracle.Routing.Panel
