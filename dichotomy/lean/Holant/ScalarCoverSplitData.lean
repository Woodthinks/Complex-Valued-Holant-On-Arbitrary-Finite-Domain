import Holant.ScalarCoverPairing

/-! Exact separation of a physical cover after a compatible occupation
is fixed. Registered coordinates and pure routes are summed separately. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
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
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

abbrev KeptWord := ∀ e : B.KeptWire edge x, B.axisCarrier x e.val
abbrev PureWord := ∀ e : B.PureWire edge x, B.axisCarrier x e.val

def keptWireAt (u : Ω × V) (i : retained x u) : B.KeptWire edge x :=
  ⟨(B.axisPin edge ⟨u,i.val⟩).1,(B.axisRetained_row edge x h hal u i.val).mpr i.property⟩

def keptRow (y : B.KeptWord edge x) (u : Ω × V) :
    Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) :=
  fun i => (B.axisRead edge x h u i.val).symm (y (B.keptWireAt edge x h hal u i))

def pureCoordinate (z : B.PureWord edge x) (p : CoverPair x T) (b : Bool) :
    W.Row p.1.2 (x p.1.1 p.1.2).val ((T p.1).ready.tip p.2.val b) :=
  (B.axisRead edge x h p.1 ((T p.1).ready.tip p.2.val b)).symm (z (B.pureWireAt edge x h hal T p b))

abbrev PairTable (p : CoverPair x T) :=
  Matrix (W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.1)
    (W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.2) ℂ

abbrev KeptTable := ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → ℂ

def keptSum (reg : KeptTable x) : ℂ :=
  ∑ y : B.KeptWord edge x, ∏ u : Ω × V, reg u (B.keptRow edge x h hal y u)

def pureSum (M : ∀ p : CoverPair x T, PairTable x T p) : ℂ :=
  ∑ z : B.PureWord edge x, ∏ p : CoverPair x T, M p (B.pureCoordinate edge x h hal T z p false)
    (B.pureCoordinate edge x h hal T z p true)

def pureLocalTerm (M : ∀ p : CoverPair x T, PairTable x T p)
    (u : Ω × V) (y : Config (W.Row u.2 (x u.1 u.2).val)) : ℂ :=
  ∏ p : (T u).ready.LeftOut (retained x u), M ⟨u,p⟩ (y p.val.val.1) (y p.val.val.2)

def RowSeparation {L : Set ℂ} (book : ∀ v, Book F f L v) (reg : KeptTable x)
    (M : ∀ p : CoverPair x T, PairTable x T p) : Prop :=
  ∀ (u : Ω × V) (y : Config (W.Row u.2 (x u.1 u.2).val)),
    (book u.2).g (x u.1 u.2) y = reg u (fun i => y i.val) * pureLocalTerm x T M u y

omit [Fintype Ω] [DecidableEq Ω] in
theorem keptRow_restrict (y : ∀ e, B.axisCarrier x e) (u : Ω × V) :
    B.keptRow edge x h hal (fun e => y e.val) u =
      fun j : retained x u => B.axisRows edge x h y u j.val := by
  funext j
  let e := (B.axisPin edge ⟨u,j.val⟩).1
  let r := (B.axisRead edge x h u j.val).symm
  change r (y e) = r (y e)
  rfl

omit [Fintype Ω] [DecidableEq Ω] in
theorem pureCoordinate_restrict (y : ∀ e, B.axisCarrier x e) (p : CoverPair x T) (b : Bool) :
    B.pureCoordinate edge x h hal T (fun e => y e.val) p b =
      B.axisRows edge x h y p.1 ((T p.1).ready.tip p.2.val b) := by
  let i := (T p.1).ready.tip p.2.val b
  let e := (B.axisPin edge ⟨p.1,i⟩).1
  let r := (B.axisRead edge x h p.1 i).symm
  change r (y e) = r (y e)
  rfl

end Holant.Pauli.Sites.Selection.Plan.Viewed
