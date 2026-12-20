import Holant.ScalarCoverIntegralBookRow
import Holant.ScalarCoverIntegralRows
import Holant.ScalarBookPurePalette


/-! A normalized complex factorization is chosen independently for each occupied site. -/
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


abbrev PureNormalization (a : IntegralRows ν book x T) : Prop :=
  ∀ p : CoverPair x T, Book.NormalizedPair (x p.1.1 p.1.2) (T p.1) p.2 ((a.pure p).map ν.A.subtype)

abbrev ChosenRow (u : Ω × V) := Book.ChosenRow (book u.2) (x u.1 u.2) (T u) ν

omit [DecidableEq D] in
theorem chosenRow_exists (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) (u : Ω × V) :
    Nonempty (ChosenRow x T ν book u) :=
  (book u.2).chosenRow_exists (x u.1 u.2) (T u) ν hν hM

end Holant.Pauli.Sites.Selection.Plan.Viewed
