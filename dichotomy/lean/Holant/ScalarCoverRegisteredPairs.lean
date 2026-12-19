import Holant.ScalarCoverFibreData
import Holant.MachineRegisteredRetained

/-! Enumerate the retained pure pairs of the actual physical fibre. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

abbrev CoverRetainedPair := Σ u : Ω × V, (T u).ready.Taken (retained x u)
abbrev CoverFreeTip := Σ u : Ω × V, (T u).ready.Alone

def retainedPairPort (p : CoverRetainedPair x T) (b : Bool) : retained x p.1 :=
  (W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready).keptEnd p.2 b

private def sigmaBool {X : Type} (Y : X → Type) : (Σ x, Y x × Bool) ≃ (Σ x,Y x) × Bool :=
  ⟨fun ⟨x,y,b⟩ => (⟨x,y⟩,b),fun (⟨x,y⟩,b) => ⟨x,y,b⟩,fun _ => rfl,fun _ => rfl⟩

def retainedPairRoster : CoverFreeTip x T ⊕ (CoverRetainedPair x T × Bool) ≃ (Σ u, ↥(retained x u)) :=
  let e := (Equiv.refl (CoverFreeTip x T)).sumCongr
    (sigmaBool (fun u => (T u).ready.Taken (retained x u))).symm
  let d := (Equiv.sigmaSumDistrib (fun u : Ω × V => (T u).ready.Alone)
    (fun u : Ω × V => (T u).ready.Taken (retained x u) × Bool)).symm
  (e.trans d).trans (Equiv.sigmaCongrRight fun u =>
    (W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready).inside)

omit [DecidableEq D] in
@[simp] theorem retainedPairRoster_pair (p : CoverRetainedPair x T) (b : Bool) :
    retainedPairRoster x T (.inr (p,b)) = ⟨p.1,retainedPairPort x T p b⟩ := rfl

def retainedPairEnds : CoverFreeTip x T ⊕ (CoverRetainedPair x T × Bool) ≃ B.KeptWire edge x × Bool :=
  (retainedPairRoster x T).trans (B.fibreKeptEnds edge x h hal)

theorem retainedPairEnds_pair (p : CoverRetainedPair x T) (b : Bool) :
    B.retainedPairEnds edge x h hal T (.inr (p,b)) =
      B.fibreKeptEnds edge x h hal ⟨p.1,retainedPairPort x T p b⟩ := rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
