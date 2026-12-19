import Holant.ScalarCoverBooks
import Holant.ScalarBookBranches
import Holant.MachineWiringMatching

/-! Compatible classical labels identify the typed slot alphabet on a cover
wire. The raw phase-free trace then reads directly as a typed wiring sum. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array
open Many.Local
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

open Quadratic.Mixed

def coverSector (z : Ω × C) : W.J (headAt pin z.2) :=
  (B.branchNetwork f).label z.2 false (x z.1 ((B.branchNetwork f).site z.2 false))

abbrev coverCarrier (z : Ω × C) : Type :=
  Config ((W.item (headAt pin z.2)).L.T (B.coverSector x z))

abbrev localGrouped (u : Ω × V) (i : I u.2) : Type :=
  Config ((W.item ⟨u.2,i⟩).L.T ((x u.1 u.2).val i))

def coverSides : (Σ u : Ω × V, I u.2) ≃ (Σ _ : Ω × C, Bool) :=
  (liftPin pin edge).trans (Equiv.sigmaEquivProd (Ω × C) Bool).symm

variable (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

omit [Fintype Ω] [DecidableEq Ω] in
include h in
theorem coverBlock (u : Ω × V) (i : I u.2) :
    (B.rename ⟨u.2,i⟩).block ((x u.1 u.2).val i) =
      B.coverSector x ((liftPin pin edge) ⟨u,i⟩).1 := by
  have aux (q : Ω) (p : Σ v,I v) :
      HEq ((B.rename p).block ((x q p.1).val p.2))
        (B.coverSector x (if (pin p).2 then (edge (pin p).1).symm q else q,(pin p).1)) := by
    obtain ⟨⟨e,b⟩,rfl⟩ := pin.symm.surjective p
    have hl := B.branchNetwork_label_heq e b (x q ((pin.symm (e,b)).1))
    have hb := ((B.rename (pin.symm (e,b))).on_block
      ((x q ((pin.symm (e,b)).1)).val ((pin.symm (e,b)).2))).trans hl.symm
    refine hb.trans ?_
    rw [pin.apply_symm_apply]
    cases b
    · rfl
    · exact heq_of_eq (by
        have he := h ((edge e).symm q) e
        rw [Equiv.apply_symm_apply] at he
        exact he)
  exact eq_of_heq (aux u.1 ⟨u.2,i⟩)

def coverSlot (u : Ω × V) (i : I u.2) :
    localGrouped x u i ≃ B.coverCarrier x ((coverSides (pin:=pin) edge) ⟨u,i⟩).1 :=
  ((B.rename ⟨u.2,i⟩).words ((x u.1 u.2).val i)).trans
    (Equiv.cast (congrArg (fun j => Config ((W.item (headAt pin (pin ⟨u.2,i⟩).1)).L.T j))
      (B.coverBlock edge x h u i)))

def placedCarrier (e : Ω × C) : B.coverCarrier x e ↪ D where
  toFun j := P.loc e.2 ⟨B.coverSector x e,j⟩
  inj' _j _k he := eq_of_heq (Sigma.mk.inj ((P.loc e.2).injective he)).2

omit [Fintype Ω] [DecidableEq Ω] in
theorem coverSlot_reads (u : Ω × V) (i : I u.2)
    (y : Config (W.Row u.2 (x u.1 u.2).val)) :
    B.word u.2 (x u.1 u.2).val y i =
      B.placedCarrier x ((coverSides (pin:=pin) edge) ⟨u,i⟩).1
        (B.coverSlot edge x h u i (group (W.grids u.2) (x u.1 u.2).val y i)) := by
  apply congrArg (P.loc (pin ⟨u.2,i⟩).1)
  refine Sigma.ext (B.coverBlock edge x h u i) ?_
  exact (cast_heq _ _).symm

theorem cover_phaseFree_slots {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ) :
    trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2))) =
      ∑ y : ∀ e, B.coverCarrier x e, ∏ u,
        (book u.2).g (x u.1 u.2)
          ((group (W.grids u.2) (x u.1 u.2).val).symm
            (Matching.row (coverSides (pin:=pin) edge) (B.coverSlot edge x h) y u)) := by
  rw [B.cover_phaseFree_matching book hU]
  dsimp only
  let value (y : Matching.States (localGrouped x)) := ∏ u, (book u.2).g (x u.1 u.2)
    ((group (W.grids u.2) (x u.1 u.2).val).symm (y u))
  rw [← Matching.filter (coverSides (pin:=pin) edge) (B.coverSlot edge x h) value]
  let reindex : (∀ u : Ω × V, Config (W.Row u.2 (x u.1 u.2).val)) ≃
      Matching.States (localGrouped x) :=
    Equiv.piCongrRight (fun u : Ω × V => group (W.grids u.2) (x u.1 u.2).val)
  apply Fintype.sum_equiv reindex
  intro y
  let z : Matching.States (localGrouped x) := fun u => group (W.grids u.2) (x u.1 u.2).val (y u)
  have hr : (∏ u, (book u.2).g (x u.1 u.2) (y u)) = value z := by
    simp only [value,z,Equiv.symm_apply_apply]
  rw [hr]
  apply congrArg (value z * ·)
  refine Finset.prod_congr rfl fun e _ => ?_
  have hread (b : Bool) :
      endpoint (liftPin pin edge) (fun u => B.word u.2 (x u.1 u.2).val) y e b =
        B.placedCarrier x e (Matching.endpoints (coverSides (pin:=pin) edge) (B.coverSlot edge x h) z e b) := by
    let p := (liftPin pin edge).symm (e,b)
    have he : coverSides (pin:=pin) edge ⟨p.1,p.2⟩ = ⟨e,b⟩ := by
      change (Equiv.sigmaEquivProd (Ω × C) Bool).symm (liftPin pin edge p) = _
      rw [show liftPin pin edge p = (e,b) from Equiv.apply_symm_apply _ _]
      rfl
    have hw := B.coverSlot_reads edge x h p.1 p.2 (y p.1)
    have hv := Matching.slot (coverSides (pin:=pin) edge) (B.coverSlot edge x h) z p.1 p.2
    change B.word p.1.2 (x p.1.1 p.1.2).val (y p.1) p.2 = _
    rw [hw,← hv,he]
  rw [hread false, hread true]
  let a := Matching.endpoints (coverSides (pin:=pin) edge) (B.coverSlot edge x h) z e false
  let b := Matching.endpoints (coverSides (pin:=pin) edge) (B.coverSlot edge x h) z e true
  change (if B.placedCarrier x e a = B.placedCarrier x e b then 1 else 0) =
    if b = a then 1 else 0
  by_cases he : b = a
  · exact (ite_eq_left (congrArg (B.placedCarrier x e) he.symm)).trans (ite_eq_left he).symm
  · exact (ite_eq_right (fun e₀ => he ((B.placedCarrier x e).injective e₀).symm)).trans
      (ite_eq_right he).symm

end Holant.Pauli.Sites.Selection.Plan.Viewed
