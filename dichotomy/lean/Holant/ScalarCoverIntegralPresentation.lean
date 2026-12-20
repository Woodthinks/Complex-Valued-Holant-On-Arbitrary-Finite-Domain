import Holant.ScalarCoverIntegralTable
import Holant.ScalarCoverIntegralChosenRow

/-! Assemble the locally chosen factors into the numerical cover presentation. -/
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

def normalizedIntegralPresentation (hν : ν.Avoids (protect L))
    (hM : ν.Avoids (protect (detNormalized L (Fintype.card D)))) :
    {a : IntegralRows ν book x T // PureNormalization x T ν book a} :=
  let src := fun u : Ω × V => Classical.choice (chosenRow_exists x T ν book hν hM u)
  let rows : CoverIntegralData x T ν := liftedData ν
    (U := Ω × V) (J := CoverPair x T) (R := RetainedRow x)
    (L := fun p => Book.PairLeft (x p.1.1 p.1.2) (T p.1) p.2)
    (H := fun p => Book.PairRight (x p.1.1 p.1.2) (T p.1) p.2)
    (fun u => (src u).ket) (fun p => (src p.1).pair p.2)
    (fun u => (src u).live)
    (fun p i j nz => hM _ (Or.inl ((src p.1).listed p.2 i j)) nz)
  ⟨⟨rows,fun u => (src u).shape,fun u => (src u).factor⟩,fun p => (src p.1).normalized p.2⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
