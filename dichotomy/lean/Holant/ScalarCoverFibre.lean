import Holant.ScalarCoverFibreData
import Holant.MachineTypedFibre

/-! A compatible physical occupation gives the actual `Fibre` passed to
the arithmetic solver. Register incidences come from the retained axes,
while the pure wiring uses the two oriented tips of each local factor. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {K : Type}

variable {Γ : B.KeptWire edge x → Type} [∀ e, Fintype (Γ e)]
  (Q : ∀ e : B.KeptWire edge x, Γ e → Relay.Label (B.axisCarrier x e.val) K)
  (reg : ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K)
  (M : ∀ p : CoverPair x T, ResiduePair x T p)

def typedFibre [CommSemiring K] : TypedFibre K :=
  @TypedFibre.mk K (Ω × V) (B.KeptWire edge x) (B.PureWire edge x)
    (fun u => ↥(retained x u)) (fun u => (T u).ready.LeftOut (retained x u))
    (inferInstanceAs (Fintype (Ω × V)))
    (inferInstanceAs (Fintype (B.KeptWire edge x)))
    (inferInstanceAs (Fintype (B.PureWire edge x)))
    (fun u => inferInstanceAs (Fintype ↥(retained x u)))
    (fun u => inferInstanceAs (Fintype ((T u).ready.LeftOut (retained x u))))
    (B.fibreKeptEnds edge x h hal) (B.pureEnds edge x h hal T)
    (fun e => B.axisCarrier x e.val) (fun e => B.axisCarrier x e.val)
    (fun e => (W.item (headAt pin e.val.1.2)).L.dim (B.coverSector x e.val.1) e.val.2)
    (fun e => (W.item (headAt pin e.val.1.2)).L.live (B.coverSector x e.val.1) e.val.2)
    (fun e => (W.item (headAt pin e.val.1.2)).L.dim (B.coverSector x e.val.1) e.val.2)
    Γ (fun e => inferInstanceAs (Fintype (Γ e))) Q (B.fibreLocalData edge x h hal T reg M)

def solverFibre [Field K] : Fibre K := (B.typedFibre edge x h hal T Q reg M).fibre

omit [DecidableEq Ω] in
theorem solverFibre_bounded [Field K] {w : ℕ} (width : ∀ v, Fintype.card (W.Positions v) ≤ w) :
    (B.solverFibre edge x h hal T Q reg M).Bounded (Fintype.card D) w := by
  apply TypedFibre.bounded
  · intro e
    exact (W.item (headAt pin e.val.1.2)).L.slot_le (B.coverSector x e.val.1) e.val.2
  · intro e
    exact (W.item (headAt pin e.val.1.2)).L.slot_le (B.coverSector x e.val.1) e.val.2
  · intro u
    exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (width u.2)
  · intro u
    apply le_trans _ (width u.2)
    exact Fintype.card_le_of_injective (fun j => (T u).ready.tip j.val false)
      (fun a b same => Subtype.ext ((T u).ready.tips same).1)

end Holant.Pauli.Sites.Selection.Plan.Viewed
