import Holant.ChannelFlagPortValues
import Holant.ChannelFlagSurveys

/-! Passage between a tuple of slot marks and the physical coordinate carriers. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
variable {P : Plan pin A F} (B : P.Viewed)

open Channel.Filtration.Physical (here Fine)
variable (H : Holant.Pauli.Physical S) (v : V) (a : W.LabelsAt v) (l : W.Positions v → D)


def fine : Fine (Channel.Filtration.Physical.here pin (fun c => (P.grids H c).data) v) where
  block i := Sum.inl ((B.rename ⟨v,i⟩).block (a i))
  label i j := l ⟨i,(B.rename ⟨v,i⟩).axis.symm j⟩

def axis : W.Positions v ≃ (B.fine H v a l).Position :=
  Equiv.sigmaCongrRight (fun i => (B.rename ⟨v,i⟩).axis)

abbrev Mark (A : W.Diagonal r) (v : V) (a : W.LabelsAt v) (i : W.Positions v) :
    W.Row v a i → D := (A ⟨v,i.1⟩).mark (a i.1) i.2

abbrev Carrier (A : W.Diagonal r) (v : V) (a : W.LabelsAt v) (l : W.Positions v → D)
    (i : W.Positions v) := {x : W.Row v a i // Mark A v a i x = l i}

def cell (i : W.Positions v) : Carrier A v a l i ≃ (B.fine H v a l).Vec (B.axis H v a l i) :=
  Equiv.subtypeEquiv ((B.rename ⟨v,i.1⟩).cell (a i.1) i.2) (by
    intro x
    let e := B.rename ⟨v,i.1⟩
    change Mark A v a i x = l i ↔ (A (headAt pin (pin ⟨v,i.1⟩).1)).mark (e.block (a i.1)) (e.axis i.2) (e.cell (a i.1) i.2 x) = l ⟨i.1,e.axis.symm (e.axis i.2)⟩
    have h := congrArg (fun k => l ⟨i.1,k⟩) (e.axis.symm_apply_apply i.2)
    exact iff_of_eq (congrArg₂ Eq (e.labels (a i.1) i.2 x).symm h.symm))

def rows : Config (Carrier A v a l) ≃ (B.fine H v a l).Word :=
  (Equiv.piCongrRight (B.cell H v a l)).trans (Equiv.piCongrLeft _ (B.axis H v a l))

theorem rows_cell (x : Config (Carrier A v a l)) (i : W.Positions v) :
    B.rows H v a l x (B.axis H v a l i) = B.cell H v a l i (x i) := by
  simp only [rows,Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
  rfl

theorem row_eq (x : Config (Carrier A v a l)) :
    (B.fine H v a l).row (B.rows H v a l x) = B.word v a (fun i => (x i).val) := by
  funext i
  let e := B.rename ⟨v,i⟩
  let y := fun j => (x ⟨i,j⟩).val
  have hv : (fun j => (B.rows H v a l x ⟨i,j⟩).val) = e.words (a i) y := by
    funext j
    obtain ⟨k,rfl⟩ := e.axis.surjective j
    change (B.rows H v a l x (B.axis H v a l ⟨i,k⟩)).val = _
    rw [rows_cell]
    exact (e.reads (a i) y k).symm
  exact congrArg (fun m => P.loc (pin ⟨v,i⟩).1 ⟨e.block (a i),m⟩) hv

end Plan.Viewed
end Holant.Pauli.Sites.Selection
