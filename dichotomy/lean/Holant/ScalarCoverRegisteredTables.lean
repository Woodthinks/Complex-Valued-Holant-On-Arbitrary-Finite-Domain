import Holant.ScalarCoverRegisteredPairs
import Holant.ScalarBookRetained
import Holant.MachineRegisteredSlice

/-! Integral register rows and slices at their retained pure pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {Ω : Type} {f : Input ℂ D I} {k : Type} [Field k]
  {x : Ω → ∀ v, Occupied W f v} {T : ∀ u, CoverBlock (A:=A) (F:=F) x u}

abbrev IntegralRetainedTable (ν : Descent.Place k) (x : Ω → ∀ v, Occupied W f v) :=
  ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → ν.A

variable (ν : Descent.Place k) (reg : IntegralRetainedTable ν x)

def RetainedSource : Prop :=
  ∀ u, ∃ c : ℂ, c ≠ 0 ∧ ∀ a, ν.A.subtype (reg u a) = c * Book.residualRow (x u.1 u.2) (T u) a

variable (p : CoverRetainedPair x T)

abbrev RetainedPairWord := Slice (W.Row p.1.2 (x p.1.1 p.1.2).val) (retained x p.1)

abbrev RetainedPairCarrier (b : Bool) :=
  W.Row p.1.2 (x p.1.1 p.1.2).val (retainedPairPort x T p b).val

def retainedSlice (base : RetainedPairWord p) :
    Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) ν.A :=
  (W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready).keptSlice p.2 (reg p.1) base

abbrev physicalRetainedPair : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) ℂ :=
  Ready.Retained.moved (T p.1).Q (fun i => (rowFrame F p.1.2 (x p.1.1 p.1.2).val i).val) p.2.val

end Holant.Pauli.Sites.Selection.Plan.Viewed
