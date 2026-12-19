import Holant.ClassicalTravel
import Holant.ChannelFlagSurveyCover

/-! Physical sites and their signed names. Only the occupied classical blocks
are named. Their names are unique regardless of the number of tuples. -/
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
abbrev formats (P : Plan pin A F) (H : Holant.Pauli.Physical S) :=
  fun c => (P.grids H c).data

def address (x : W.Point) (l : D) : Site (formats P H) :=
  ⟨(pin x.1).1,.inl ((B.rename x.1).block x.2.1),(B.rename x.1).axis x.2.2,l⟩

def name (q : W.Point × D) : Site (formats P H) × Bool :=
  (B.address H q.1 q.2,!(pin q.1.1).2)

theorem name_injective : Function.Injective (B.name H) := by
  rintro ⟨⟨p,i,a⟩,l⟩ ⟨⟨q,j,b⟩,r⟩ h
  have hr : (pin p).1 = (pin q).1 :=
    congrArg (fun k : Site (formats P H) × Bool => k.1.1) h
  have ht : (!(pin p).2) = (!(pin q).2) := congrArg Prod.snd h
  have hc : p = q := pin.injective (Prod.ext hr (by simpa using congrArg Bool.not ht))
  subst q
  have he : B.address H ⟨p,i,a⟩ l = B.address H ⟨p,j,b⟩ r :=
    congrArg Prod.fst h
  have ha := eq_of_heq (Sigma.mk.inj he).2
  have hb : Sum.inl ((B.rename p).block i) =
      (Sum.inl ((B.rename p).block j) : (formats P H (pin p).1).Block) :=
    (Sigma.mk.inj ha).1
  obtain rfl := (B.rename p).block.injective (Sum.inl.inj hb)
  have hk := eq_of_heq (Sigma.mk.inj ha).2
  obtain rfl := (B.rename p).axis.injective (Sigma.mk.inj hk).1
  obtain rfl := eq_of_heq (show HEq l r from (Sigma.mk.inj hk).2)
  rfl

def index (q : W.Point) (l : D) :
    Channel.Filtration.Physical.Carrier (formats P H) (B.address H q l) → SpaceAt q :=
  fun u => ((B.rename q.1).cell q.2.1 q.2.2).symm u.val

theorem index_heq (q : W.Point) (l : D)
    (u : Channel.Filtration.Physical.Carrier (formats P H) (B.address H q l)) :
    HEq (B.index H q l u) u.val := by
  have h := (B.rename q.1).on_cell q.2.1 q.2.2 (B.index H q l u)
  exact h.symm.trans (heq_of_eq (((B.rename q.1).cell q.2.1 q.2.2).apply_symm_apply u.val))

theorem index_inj (q : W.Point) (l : D) : Function.Injective (B.index H q l) :=
  fun _ _ h => Subtype.ext (((B.rename q.1).cell q.2.1 q.2.2).symm.injective h)

def frame (q : W.Point × D) :
    Matrix (SpaceAt q.1) (Doubled (Channel.Filtration.Physical.Carrier (formats P H)) (B.name H q)) ℂ :=
  (chosen F q.1).valᴴ.submatrix id (B.index H q.1 q.2)

theorem slice_iso {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (V : Rot X) (j : Y → X) (h : Function.Injective j) :
    (V.valᴴ.submatrix id j)ᴴ * (V.valᴴ.submatrix id j) = 1 := by
  ext i k
  have he : ((V.valᴴ.submatrix id j)ᴴ * (V.valᴴ.submatrix id j)) i k =
      (V.val * V.valᴴ) (j i) (j k) := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,star_star]
  simp only [he,rot_right,Matrix.one_apply,h.eq_iff]

theorem frame_iso (q : W.Point × D) : (B.frame H q)ᴴ * B.frame H q = 1 :=
  slice_iso (chosen F q.1) _ (B.index_inj H q.1 q.2)

end Plan.Viewed
end Holant.Pauli.Sites.Selection
