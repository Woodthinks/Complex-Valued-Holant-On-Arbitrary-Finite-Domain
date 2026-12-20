import Holant.ScalarCoverSectorLabels
import Holant.ScalarEmpiricalResidue

/-! The single-sheet grouped axis words enumerate precisely the
summands belonging to an assigned tuple of mask labels. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus Oracle.Chart
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed) {f : Input ℂ D I}
  (edge : C → Equiv.Perm Unit) (x : Unit → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))

private theorem grouped_axis_row (y : ∀ e, B.axisCarrier x e) (u : Unit × V) (i : I u.2) :
    B.coverSlot edge x h u i (group (W.grids u.2) (x u.1 u.2).val (B.axisRows edge x h y u) i) =
      B.axisAssignments x y ((coverSides (pin:=pin) edge) ⟨u,i⟩).1 := by
  funext j
  obtain ⟨l,rfl⟩ := (B.rename ⟨u.2,i⟩).axis.surjective j
  exact (B.axisRead_grouped edge x h u ⟨i,l⟩ (B.axisRows edge x h y u)).trans
    ((B.axisRead edge x h u ⟨i,l⟩).apply_symm_apply _)

/-- A one-sheet occupation enumerates exactly the words in its sector. -/
theorem cover_labelledSum {k : Type} [CommSemiring k] (g : Input k D I) :
    (∑ y : ∀ e, B.axisCarrier x e, ∏ u : Unit × V,
      g u.2 (B.word u.2 (x u.1 u.2).val (B.axisRows edge x h y u))) =
      labelledSum pin (W.J ∘ headAt pin) P.mask (fun c => B.coverSector x ((),c)) g := by
  let put (y : ∀ e, B.axisCarrier x e) (c : C) :=
    B.placedCarrier x ((),c) (B.axisAssignments x y ((),c))
  have inj : Function.Injective put := by
    intro y z same
    apply (B.axisAssignments x).injective
    funext e
    rcases e with ⟨⟨⟩,c⟩
    exact (B.placedCarrier x ((),c)).injective (congrFun same c)
  unfold labelledSum
  let _ : Fintype (C → D) := @Pi.instFintype C (fun _ => D)
    (fun a b => Classical.propDecidable (a = b)) _ (fun _ => inferInstance)
  refine Fintype.sum_of_injective put inj
    (fun y => ∏ u : Unit × V, g u.2 (B.word u.2 (x u.1 u.2).val (B.axisRows edge x h y u)))
    (fun z => if ∀ c,P.mask c (B.coverSector x ((),c)) (z c)
      then ∏ v,g v (layout pin (z,z) v) else 0) ?_ ?_
  · intro z hz
    apply ite_eq_right
    intro valid
    choose a ha using valid
    let w : ∀ e, B.coverCarrier x e := fun ⟨(),c⟩ => a c
    refine hz ⟨(B.axisAssignments x).symm w,?_⟩
    funext c
    simp only [put,Equiv.apply_symm_apply]
    exact (ha c).symm
  · intro y
    have allowed : ∀ c, P.mask c (B.coverSector x ((),c)) (put y c) :=
      fun c => ⟨B.axisAssignments x y ((),c),rfl⟩
    rw [ite_eq_left allowed]
    let drop : Unit × V ≃ V := ⟨Prod.snd,fun v => ((),v),fun ⟨(),_⟩ => rfl,fun _ => rfl⟩
    refine Fintype.prod_equiv drop
      (fun u => g u.2 (B.word u.2 (x u.1 u.2).val (B.axisRows edge x h y u)))
      (fun v => g v (layout pin (put y,put y) v)) ?_
    rintro ⟨⟨⟩,v⟩
    refine congrArg (g v) ?_
    funext i
    rw [B.coverSlot_reads edge x h,B.grouped_axis_row edge x h]
    have idx : ((coverSides (pin:=pin) edge) ⟨((),v),i⟩).1 = ((),(pin ⟨v,i⟩).1) :=
      Prod.ext (Subsingleton.elim _ _) rfl
    refine (congrArg (fun e => B.placedCarrier x e (B.axisAssignments x y e)) idx).trans ?_
    change put y (pin ⟨v,i⟩).1 =
      if (pin ⟨v,i⟩).2 then put y (pin ⟨v,i⟩).1 else put y (pin ⟨v,i⟩).1
    simp only [ite_self]


end Holant.Pauli.Sites.Selection.Plan.Viewed
