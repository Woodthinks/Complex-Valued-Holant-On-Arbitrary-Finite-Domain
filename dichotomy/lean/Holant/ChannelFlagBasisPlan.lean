import Holant.ChannelFlagPlacementMatch

/-! A replayable placement grid determined by the chosen product coordinates. -/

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

namespace Plan
variable (P : Plan pin A F)

theorem reads (c : C) (j : (W.item (headAt pin c)).J) :
    physicalColumns pin r P.u (headAt pin c) * (W.item (headAt pin c)).L.V j =
      inc ℂ (PartialGrid.slot (P.loc c) j) * Profile.gate (F (headAt pin c)) j := by
  let X := physicalColumns pin r P.u (headAt pin c)
  let M := (W.item (headAt pin c)).L.V j
  let R := Profile.gate (F (headAt pin c)) j
  have e : X * (M * Rᴴ) = inc ℂ (PartialGrid.slot (P.loc c) j) := by
    ext i a
    exact congrFun (congrFun (P.shows c) i) ⟨j,a⟩
  rw [← e,Matrix.mul_assoc,Matrix.mul_assoc]
  change X * M = X * (M * ((Profile.gate (F (headAt pin c)) j)ᴴ * _))
  rw [Profile.gate_iso,Matrix.mul_one]

def grids (H : Holant.Pauli.Physical S) :
    Spin.PlacementData W pin (physicalColumns pin r P.u) (r.refined pin) := fun c => {
  loc := P.loc c
  mark := (A (headAt pin c)).mark
  spare := r.spare pin c
  free := by
    intro d hd
    rw [P.range] at hd
    exact ite_eq_right hd
  fits := fun j => ⟨fun i => (F (headAt pin c) j i).val,fun i => rot_left (F (headAt pin c) j i),P.reads c j⟩
  covers := by
    intro j x y h
    have he := (r.names.names (headAt pin c) _ _).mpr
      (fun z hz => (A (headAt pin c)).total j H h hz)
    exact (P.labels c ⟨j,x⟩).trans (he.trans (P.labels c ⟨j,y⟩).symm)
  flags := fun j => (A (headAt pin c)).slotFlags H j _ _ (fun x => P.labels c ⟨j,x⟩) }

end Plan
end Holant.Pauli.Sites.Selection
