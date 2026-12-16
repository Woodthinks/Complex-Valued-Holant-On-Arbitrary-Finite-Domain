import Holant.CookVisits

/-! Uniform unary indexing for the rectangular schedule. Multiplicities
are read only for selecting the gate labels. Port rotation uses a fixed
number of integer operations on indices. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.MultiGraph
open Oracle
open scoped Classical

section Indices
variable (G : MultiGraph)

def upcoming (p : Fin G.gates × Bool) : G.Position :=
  G.slot.symm (finRotate G.visits (G.ports p).2)

theorem slot_number (v : G.Position) :
    (G.slot v).val = v.2.2.val + G.depth*v.2.1.val + G.row*v.1.toNat := by
  rcases v with ⟨_|_,i,j⟩ <;> rfl

theorem position_number (i : Fin G.gates) (b : Bool) :
    (G.ports (i,b)).2.val =
      (G.number.symm i).2.2.val + G.depth *
        (if b then (G.number.symm i).1.val else (G.number.symm i).2.1.val) +
        G.row*b.toNat := by
  cases b <;> rfl

theorem home_number (i : Fin G.gates) (b : Bool) :
    (G.ports (i,b)).1.val =
      if b then (G.number.symm i).2.1.val else (G.number.symm i).1.val := by
  cases b <;> rfl

theorem rotation_number (p : Fin G.gates × Bool) :
    (G.rotate p).1.val = if (G.upcoming p).1 then
      (G.upcoming p).2.2.val + G.depth * (G.ports p).1.val + G.row * (G.upcoming p).2.1.val
    else
      (G.upcoming p).2.2.val + G.depth * (G.upcoming p).2.1.val + G.row * (G.ports p).1.val := by
  change (G.number (G.rearrange.symm ((G.ports p).1,G.upcoming p)).1).val = _
  rcases eq : G.upcoming p with ⟨_|_,i,k⟩ <;> rfl

theorem rotation_side (p : Fin G.gates × Bool) : (G.rotate p).2 = (G.upcoming p).1 := by
  change (G.rearrange.symm ((G.ports p).1,G.upcoming p)).2 = _
  rcases eq : G.upcoming p with ⟨_|_,i,k⟩ <;> rfl

end Indices

namespace Available
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {G : X → MultiGraph} (h : Available ε ok enc G)
variable (i : (x : X) → Fin (G x).gates) (hi : Unary ε ok enc (fun x => (i x).val))
include h hi

theorem parts :
    Unary ε ok enc (fun x => ((G x).number.symm (i x)).1.val) ∧
    Unary ε ok enc (fun x => ((G x).number.symm (i x)).2.1.val) ∧
    Unary ε ok enc (fun x => ((G x).number.symm (i x)).2.2.val) := by
  have d := h.total.add (.const _ 1)
  have row := h.order.mul d
  exact ⟨hi.div row,(hi.mod row).div d,(hi.mod row).mod d⟩

theorem tag : Known ε ok enc (fun x => (G x).schedule.label (i x)) := by
  obtain ⟨u,v,k⟩ := h.parts i hi
  have m := h.entries id (fun x => ((G x).number.symm (i x)).1)
    (fun x => ((G x).number.symm (i x)).2.1) (.identity _) u v
  apply ((k.lt m).map (fun p => decide p)).cong
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [used]

theorem rotation (b : Bool) :
    Unary ε ok enc (fun x => ((G x).rotate (i x,b)).1.val) ∧
    Known ε ok enc (fun x => ((G x).rotate (i x,b)).2) := by
  obtain ⟨u,v,k⟩ := h.parts i hi
  have d := h.total.add (.const _ 1)
  have row := h.order.mul d
  have home : Unary ε ok enc (fun x => ((G x).ports (i x,b)).1.val) := by
    simp only [home_number]
    cases b
    · exact u
    · exact v
  have last : Unary ε ok enc (fun x => ((G x).ports (i x,b)).2.val) := by
    simp only [position_number]
    cases b
    · exact (k.add (d.mul v)).add (row.mul (.const _ _))
    · exact (k.add (d.mul u)).add (row.mul (.const _ _))
  have cur : Unary ε ok enc
      (fun x => (finRotate (G x).visits ((G x).ports (i x,b)).2).val) := by
    simp only [Routing.rotate_val]
    exact (last.add (.const _ 1)).mod ((Unary.const enc 2).mul row)
  have high : Unary ε ok enc (fun x => (finProdFinEquiv.symm
      (show Fin (2 * (G x).row) from finRotate _ ((G x).ports (i x,b)).2)).1.val) :=
    cur.div row
  have dir : Known ε ok enc (fun x => ((G x).upcoming (i x,b)).1) :=
    (Unary.asFin high).map Diagram.loopNo.symm
  have r := (cur.mod row).div d
  have j := (cur.mod row).mod d
  refine ⟨?_,dir.cong (fun x => ((G x).rotation_side (i x,b)).symm)⟩
  apply ((dir.map (fun a => a = true)).choose
    ((j.add (d.mul home)).add (row.mul r))
    ((j.add (d.mul r)).add (row.mul home))).cong
  intro x
  exact ((G x).rotation_number (i x,b)).symm

omit hi in
theorem schedule : TwoWire.Available ε ok enc (fun x => (G x).schedule) := by
  let n := fun x => (G x).gates
  have r := h.read Sigma.fst (Builds.base enc n)
  have j := Unary.index (ε := ε) (ok := ok) enc n
  exact ⟨h.order.mul (h.order.mul (h.total.add (.const _ 1))), r.tag Sigma.snd j,
    fun b => (r.rotation Sigma.snd j b).1,fun b => (r.rotation Sigma.snd j b).2⟩

end Available
end Holant.Cook.MultiGraph
