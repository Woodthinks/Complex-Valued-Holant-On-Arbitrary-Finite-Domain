import Holant.ScalarCoverSlots

/-! Expanding a grouped wire keeps each virtual matrix axis as a separate
wire. The two ends identify the same sector, axis and chosen carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)

abbrev axisAt (e : Ω × C) := (W.item (headAt pin e.2)).L.I
abbrev AxisWire := Σ e : Ω × C, axisAt (W:=W) (pin:=pin) e
abbrev axisCarrier (e : AxisWire (W:=W) (pin:=pin) (Ω:=Ω)) :=
  (W.item (headAt pin e.1.2)).L.T (B.coverSector x e.1) e.2

abbrev axisPort (u : Ω × V) := W.Positions u.2
abbrev AxisEnds := Σ u : Ω × V, axisPort (W:=W) u

def axisPin : AxisEnds (W:=W) (Ω:=Ω) ≃ AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool :=
  let regroup : (Σ p : (Ω × C) × Bool, axisAt (W:=W) (pin:=pin) p.1) ≃
      AxisWire (W:=W) (pin:=pin) (Ω:=Ω) × Bool :=
    ⟨fun p => (⟨p.1.1,p.2⟩,p.1.2),fun p => ⟨(p.1.1,p.2),p.1.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  ((Equiv.sigmaAssoc (fun (u : Ω × V) (i : I u.2) => (W.item ⟨u.2,i⟩).L.I)).symm.trans
    (Equiv.sigmaCongr (β₂ := fun p : (Ω × C) × Bool => axisAt (W:=W) (pin:=pin) p.1)
      (liftPin pin edge) (fun q => (B.rename ⟨q.1.2,q.2⟩).axis))).trans regroup

variable (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

def axisRead (u : Ω × V) (i : W.Positions u.2) :
    W.Row u.2 (x u.1 u.2).val i ≃ B.axisCarrier x (B.axisPin edge ⟨u,i⟩).1 :=
  ((B.rename ⟨u.2,i.1⟩).cell ((x u.1 u.2).val i.1) i.2).trans
    (Equiv.cast (congrArg (fun j => (W.item (headAt pin (pin ⟨u.2,i.1⟩).1)).L.T j
      ((B.rename ⟨u.2,i.1⟩).axis i.2)) (B.coverBlock edge x h u i.1)))

def axisRows (y : ∀ e, B.axisCarrier x e) (u : Ω × V) :
    Config (W.Row u.2 (x u.1 u.2).val) :=
  fun i => (B.axisRead edge x h u i).symm (y (B.axisPin edge ⟨u,i⟩).1)

def axisAssignments : (∀ e, B.axisCarrier x e) ≃ (∀ e, B.coverCarrier x e) :=
  Equiv.piCurry (fun (e : Ω × C) i => B.axisCarrier x ⟨e,i⟩)

omit [Fintype Ω] [DecidableEq Ω] in
theorem axisRead_grouped (u : Ω × V) (i : W.Positions u.2)
    (g : Config (W.Row u.2 (x u.1 u.2).val)) :
    (B.coverSlot edge x h u i.1 (group (W.grids u.2) (x u.1 u.2).val g i.1))
        ((B.rename ⟨u.2,i.1⟩).axis i.2) = B.axisRead edge x h u i (g i) := by
  have aux {J K : Type} {Y : J → K → Type} {a d : J} (e : a = d)
      (i : K) (g : Config (Y a)) :
      (Equiv.cast (congrArg (fun j => Config (Y j)) e) g) i =
        Equiv.cast (congrArg (fun j => Y j i) e) (g i) := by subst d; rfl
  let R := B.rename ⟨u.2,i.1⟩
  let J := (W.item (headAt pin (pin ⟨u.2,i.1⟩).1)).L.T
  let a := (x u.1 u.2).val i.1
  let e := B.coverBlock edge x h u i.1
  let y := fun j => g ⟨i.1,j⟩
  let k := R.axis i.2
  exact (aux (Y := J) e k (R.words a y)).trans
    (congrArg (Equiv.cast (congrArg (fun j => J j k) e)) (R.reads a y i.2))


theorem cover_phaseFree_axes {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ) :
    trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) =
      ∑ y : ∀ e, B.axisCarrier x e, ∏ u, (book u.2).g (x u.1 u.2) (B.axisRows edge x h y u) := by
  rw [B.cover_phaseFree_slots edge x h book hU]
  symm
  apply Fintype.sum_equiv (B.axisAssignments x)
  intro y
  refine Finset.prod_congr rfl fun u _ => congrArg ((book u.2).g (x u.1 u.2)) ?_
  funext i
  apply (B.axisRead edge x h u i).injective
  rw [show B.axisRead edge x h u i (B.axisRows edge x h y u i) = _ from
    (B.axisRead edge x h u i).apply_symm_apply _]
  rw [← B.axisRead_grouped edge x h]
  change y (B.axisPin edge ⟨u,i⟩).1 = B.coverSlot edge x h u i.1
    (((group (W.grids u.2) (x u.1 u.2).val)
      ((group (W.grids u.2) (x u.1 u.2).val).symm _)) i.1) _
  rw [Equiv.apply_symm_apply]
  exact (congrFun ((B.coverSlot edge x h u i.1).apply_symm_apply
    (B.axisAssignments x y (coverSides (pin:=pin) edge ⟨u,i.1⟩).1)) _).symm

end Holant.Pauli.Sites.Selection.Plan.Viewed
