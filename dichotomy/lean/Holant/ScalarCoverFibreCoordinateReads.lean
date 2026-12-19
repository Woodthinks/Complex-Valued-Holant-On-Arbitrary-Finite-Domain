import Holant.ScalarCoverFibre

/-! Numbered solver incidences and the physical cover read the same axis
letters in a common full assignment. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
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
  {Ω : Type} [Fintype Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)

private theorem transport_letter {X : Type} {A : X → Type} (f : ∀ a, A a) {p q : X} (eq : p = q) :
    cast (congrArg A eq) (f p) = f q := by subst q; rfl

private theorem transport_read {X Y : Type} {A : X → Type} (f : ∀ a, A a) {p q : X}
    (eq : p = q) (read : A q ≃ Y) :
    ((Equiv.cast (congrArg A eq)).trans read) (f p) = read (f q) := by
  subst q
  rfl

omit [Fintype Ω] in
theorem fibreRegArg_full_row (y : ∀ e, B.axisCarrier x e) (u : Ω × V) (i : retained x u) :
    B.fibreRegArg edge x h hal u i (y (B.fibreKeptEnds edge x h hal ⟨u,i⟩).1.val) =
      B.axisRows edge x h y u i.val := by
  have e := transport_letter (A := fun e : B.KeptWire edge x => B.axisCarrier x e.val)
    (fun e => y e.val) (B.fibreKeptEnds_first edge x h hal u i)
  have e' := transport_letter y (B.keptArg_index edge x h hal u i)
  exact (congrArg (B.keptArg edge x h hal u i) e).trans
    (congrArg (B.axisRead edge x h u i.val).symm e')

omit [Fintype Ω] in
theorem pureFirstArg_full_row (y : ∀ e, B.axisCarrier x e) (p : CoverPair x T) :
    B.pureFirstArg edge x h hal T p (y (B.pureEnds edge x h hal T (p,false)).1.val) =
      B.axisRows edge x h y p.1 p.2.val.val.1 := by
  let i := p.2.val.val.1
  let source := (B.pureEnds edge x h hal T (p,false)).1.val
  let target := (B.axisPin edge ⟨p.1,i⟩).1
  have e : source = target := (B.pureEnds_first edge x h hal T p false).trans
    (congrArg (fun i => (B.axisPin edge ⟨p.1,i⟩).1) ((T p.1).ready.tip_false_eq p.2.val))
  let read := (B.axisRead edge x h p.1 i).symm
  change ((Equiv.cast (congrArg (B.axisCarrier x) e)).trans read) (y source) = read (y target)
  exact @transport_read _ _ (B.axisCarrier x) y source target e read

omit [Fintype Ω] in
theorem pureLastArg_full_row (y : ∀ e, B.axisCarrier x e) (p : CoverPair x T) :
    B.pureLastArg edge x h hal T p (y (B.pureEnds edge x h hal T (p,true)).1.val) =
      B.axisRows edge x h y p.1 p.2.val.val.2 := by
  let i := p.2.val.val.2
  let source := (B.pureEnds edge x h hal T (p,true)).1.val
  let target := (B.axisPin edge ⟨p.1,i⟩).1
  have e : source = target := (B.pureEnds_first edge x h hal T p true).trans
    (congrArg (fun i => (B.axisPin edge ⟨p.1,i⟩).1) ((T p.1).ready.tip_true_eq p.2.val))
  let read := (B.axisRead edge x h p.1 i).symm
  change ((Equiv.cast (congrArg (B.axisCarrier x) e)).trans read) (y source) = read (y target)
  exact @transport_read _ _ (B.axisCarrier x) y source target e read

end Holant.Pauli.Sites.Selection.Plan.Viewed
