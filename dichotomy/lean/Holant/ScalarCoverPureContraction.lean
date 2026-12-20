import Holant.ScalarCoverFibreContraction
import Holant.ScalarCoverRegisterWords
import Holant.ExplicitApplication
import Holant.SharedTheorem

/-! Read the pure pairs in their original endpoint coordinates and sum over
the unretained wires. Restricting a complete assignment gives exactly the
same entries at both ends of each pair. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

private def endpointEntries {J Z K : Type} {A : J → Bool → Type}
    (read : Z → ∀ p b,A p b) (M : ∀ p,Matrix (A p false) (A p true) K)
    (z : Z) (p : J) : K :=
  M p (read z p false) (read z p true)

private theorem restrictEndpointEntries {J Y Z K : Type} {A : J → Bool → Type}
    (read : Z → ∀ p b,A p b) (restrict : Y → Z)
    {row : Y → ∀ p b,A p b} (same : ∀ y p b,read (restrict y) p b = row y p b)
    (M : ∀ p,Matrix (A p false) (A p true) K) (y : Y) (p : J) :
    M p (row y p false) (row y p true) = endpointEntries read M (restrict y) p :=
  congrArg₂ (fun i j => M p i j) (same y p false).symm (same y p true).symm

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v,Occupied W f v)
  (h : ∀ q e,(B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u,CoverBlock (A:=A) (F:=F) x u)
  {K : Type} [Field K]
  (M : ∀ p : CoverPair x T,ResiduePair (K:=K) x T p)

/-- Read the pair at its first and last Boolean tips. -/
def purePairEntry :=
  apply_raw% (endpointEntries (K:=K) (B.pureCoordinate edge x h hal T)) M

shared_theorem purePairEntry_restrict :=
  apply_raw% (restrictEndpointEntries (K:=K) (B.pureCoordinate edge x h hal T)
    (fun y : ∀ e,B.axisCarrier x e => fun e => y e.val)
    (B.pureCoordinate_restrict edge x h hal T)) M

def pureContraction : K :=
  ∑ z : B.PureWord edge x, ∏ p : CoverPair x T,B.purePairEntry edge x h hal T M z p

end Holant.Pauli.Sites.Selection.Plan.Viewed
