import Holant.ScalarCoverIntegralRowDet
import Holant.ScalarCoverIntegralPresentation
/-! Normalized pair rows retain determinant one at the same place. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Tour
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots}
  {Ω : Type} {f : Input ℂ D I}
  (x : Ω → ∀ v, Occupied W f v) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {k : Type} [Field k] (ν : Descent.Place k) {L : Set ℂ} (book : ∀ v, Book F f L v)

def normalizedIntegralRows (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) : IntegralRows ν book x T :=
  (normalizedIntegralPresentation x T ν book hν hM).val

omit [DecidableEq D] in
theorem normalizedIntegralRows_pure (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) :
    PureNormalization x T ν book (normalizedIntegralRows x T ν book hν hM) :=
  (normalizedIntegralPresentation x T ν book hν hM).property

omit [DecidableEq D] in
theorem normalizedIntegralRows_reduce_det (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) :
    ReducedRows x T ν book (normalizedIntegralRows x T ν book hν hM) :=
  PureNormalization.reduced_det x T ν book (a:=normalizedIntegralRows x T ν book hν hM)
    (normalizedIntegralRows_pure x T ν book hν hM)

end Holant.Pauli.Sites.Selection.Plan.Viewed
