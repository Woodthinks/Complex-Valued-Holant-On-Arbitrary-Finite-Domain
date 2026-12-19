import Holant.ChannelFlagWalkSlot
import Holant.ChannelFlagWalkWire

/-! The two incidence frames share the same restricted coordinate system.
These comparisons use equality of the physical addresses, including labels. -/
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

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
open Channel.Filtration.Physical (Site Input)
open Link
variable {P : Plan pin A F} (B : P.Viewed)
variable (H : Holant.Pauli.Physical S)

open Channel.Filtration.Physical (Carrier)
variable {x y z : W.Point} {T : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem address_aux (c d : C) (hc : c = d)
    (x : (W.item (headAt pin c)).J) (y : (W.item (headAt pin d)).J)
    (a : (W.item (headAt pin c)).L.I) (b : (W.item (headAt pin d)).L.I) (l : D)
    (hx : HEq x y) (ha : HEq a b) :
    (⟨c,.inl x,a,l⟩ : Site (formats P H)) = ⟨d,.inl y,b,l⟩ := by
  subst d
  rw [eq_of_heq hx,eq_of_heq ha]

variable (hal : Aligned N.sides pin)

include hal in
theorem address_wire (hw : W.Wire x y T) (l : D) :
    B.address H x l = B.address H y l := by
  have e : (pin x.1).1 = (pin y.1).1 := (congrArg Prod.fst (hw.ends hal)).symm
  exact address_aux (P := P) H _ _ e _ _ _ _ l
    (((B.rename x.1).on_block x.2.1).trans
      (hw.coordinates.1.trans ((B.rename y.1).on_block y.2.1).symm))
    (((B.rename x.1).on_axis x.2.2).trans
      (hw.coordinates.2.trans ((B.rename y.1).on_axis y.2.2).symm))

include hal in
theorem name_wire (hw : W.Wire x y T) (l : D) :
    B.name H (y,l) = (B.address H x l,(pin x.1).2) := by
  apply Prod.ext (B.address_wire H hal hw l).symm
  change (!(pin y.1).2) = (pin x.1).2
  rw [hw.ends hal,Bool.not_not]

def dualFrameAt (x : W.Point) (l : D) :=
  (chosen F x).valᵀ.submatrix id (B.index H x l)

theorem columns_heq {J X : Type} {K : J → Type} {i j : J} (e : i = j)
    (M : Matrix X (K i) ℂ) (R : Matrix X (K j) ℂ)
    (he : ∀ x u v,HEq u v → M x u = R x v) : HEq M R := by
  subst j
  exact heq_of_eq (Matrix.ext fun x u => he x u u HEq.rfl)

omit [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D] in
theorem val_heq {E : C → Format D} {i j : Site E}
    (e : i = j) (u : Channel.Filtration.Physical.Carrier E i) (v : Channel.Filtration.Physical.Carrier E j) (he : HEq u v) :
    HEq u.val v.val := by
  subst j
  rw [eq_of_heq he]

include hal in
theorem frame_wire (ho : W.Opposite F) (hw : W.Wire x y T) (l : D) :
    HEq (T * B.frame H (y,l)) (B.dualFrameAt H x l) := by
  have hs := (B.address_wire H hal hw l).symm
  refine columns_heq (K := Channel.Filtration.Physical.Carrier (formats P H)) hs _ _ ?_
  intro w u v h
  have he := (B.index_heq H x l v).trans
    ((val_heq hs u v h).symm.trans (B.index_heq H y l u).symm)
  rw [← show (T * (chosen F y).valᴴ) w (B.index H y l u) = (T * B.frame H (y,l)) w u
      from rfl,hw.columns ho _ _ he]
  rfl

end Plan.Viewed
end Holant.Pauli.Sites.Selection
