import Holant.ScalarCoverPairing


/-! A compatible physical occupation gives the actual `Fibre` passed to
the arithmetic solver. Register incidences come from the retained axes,
while the pure wiring uses the two oriented tips of each local factor. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace Holant.Pauli.Change.Ready
open Bundle
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type}
  [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] {f : Config A → ℂ}

theorem tip_false_eq (h : Ready f) (p : h.Pairs) : h.tip p false = p.val.1 := rfl
theorem tip_true_eq (h : Ready f) (p : h.Pairs) : h.tip p true = p.val.2 := rfl

end Holant.Pauli.Change.Ready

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
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {K : Type}

abbrev ResiduePair (p : CoverPair x T) :=
  Matrix (W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.1)
    (W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.2) K

variable  (reg : ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → K)
  (M : ∀ p : CoverPair x T, ResiduePair x T p)

omit [Fintype Ω] [DecidableEq Ω] in
theorem keptArg_index (u : Ω × V) (i : retained x u) :
    (B.keptEnds edge x h hal ⟨u,i⟩).1.val = (B.axisPin edge ⟨u,i.val⟩).1 := by
  simp only [keptEnds,Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.subtypeEquiv_apply]

def keptArg (u : Ω × V) (i : retained x u) :
    B.axisCarrier x (B.keptEnds edge x h hal ⟨u,i⟩).1.val ≃ W.Row u.2 (x u.1 u.2).val i.val :=
  (Equiv.cast (congrArg (B.axisCarrier x) (B.keptArg_index edge x h hal u i))).trans
    (B.axisRead edge x h u i.val).symm

def pureArg (p : CoverPair x T) (b : Bool) :
    B.axisCarrier x (B.pureEnds edge x h hal T (p,b)).1.val ≃
      W.Row p.1.2 (x p.1.1 p.1.2).val ((T p.1).ready.tip p.2.val b) :=
  (Equiv.cast (congrArg (B.axisCarrier x) (B.pureEnds_first edge x h hal T p b))).trans
    (B.axisRead edge x h p.1 ((T p.1).ready.tip p.2.val b)).symm

def pureFirstArg (p : CoverPair x T) :
    B.axisCarrier x (B.pureEnds edge x h hal T (p,false)).1.val ≃
      W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.1 := by
  have e := (B.pureEnds_first edge x h hal T p false).trans
    (congrArg (fun i => (B.axisPin edge ⟨p.1,i⟩).1)
      ((T p.1).ready.tip_false_eq p.2.val))
  exact (Equiv.cast (congrArg (B.axisCarrier x) e)).trans
    (B.axisRead edge x h p.1 p.2.val.val.1).symm

def pureLastArg (p : CoverPair x T) :
    B.axisCarrier x (B.pureEnds edge x h hal T (p,true)).1.val ≃
      W.Row p.1.2 (x p.1.1 p.1.2).val p.2.val.val.2 := by
  have e := (B.pureEnds_first edge x h hal T p true).trans
    (congrArg (fun i => (B.axisPin edge ⟨p.1,i⟩).1)
      ((T p.1).ready.tip_true_eq p.2.val))
  exact (Equiv.cast (congrArg (B.axisCarrier x) e)).trans
    (B.axisRead edge x h p.1 p.2.val.val.2).symm

def fibreKeptEnds : (Σ u : Ω × V, ↥(retained x u)) ≃ B.KeptWire edge x × Bool :=
  (B.keptEnds edge x h hal).trans (Equiv.sigmaEquivProd _ Bool)

omit [Fintype Ω] [DecidableEq Ω] in
theorem fibreKeptEnds_first (u : Ω × V) (i : retained x u) :
    (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1 = (B.keptEnds edge x h hal ⟨u,i⟩).1 := rfl

def fibreRegArg (u : Ω × V) (i : retained x u) :
    B.axisCarrier x (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val ≃ W.Row u.2 (x u.1 u.2).val i.val :=
  (Equiv.cast (congrArg (fun e : B.KeptWire edge x => B.axisCarrier x e.val)
    (B.fibreKeptEnds_first edge x h hal u i))).trans (B.keptArg edge x h hal u i)

def fibreLocalData [CommSemiring K] (u : Ω × V)
    (a : ∀ i : retained x u, B.axisCarrier x (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val)
    (y : ∀ j : (T u).ready.LeftOut (retained x u), B.axisCarrier x (B.pureEnds edge x h hal T (⟨u,j⟩,false)).1.val)
    (z : ∀ j : (T u).ready.LeftOut (retained x u), B.axisCarrier x (B.pureEnds edge x h hal T (⟨u,j⟩,true)).1.val) : K :=
  reg u (fun i => B.fibreRegArg edge x h hal u i (a i)) *
  ∏ j, M ⟨u,j⟩ (B.pureFirstArg edge x h hal T ⟨u,j⟩ (y j)) (B.pureLastArg edge x h hal T ⟨u,j⟩ (z j))

end Holant.Pauli.Sites.Selection.Plan.Viewed
