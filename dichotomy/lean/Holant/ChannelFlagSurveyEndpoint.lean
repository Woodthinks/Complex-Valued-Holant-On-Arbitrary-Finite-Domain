import Holant.ChannelFlagSurveyCover

/-! Exact registered and residual factorization, on every torus-labelled row. -/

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

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} (H : Holant.Pauli.Physical S)
    (avail : ∀ v,Available (N.P v) S (f v))
    (complete : W.CompleteAt f) (normal : W.Normalized f A F)
    (v : V) (a : W.LabelsAt v)


namespace Source
variable {B} {g : Input ℂ D I} (d : B.Source f g) (p : Branch F f v)

abbrev coordinate (x : (d.region v p).Word) : Config (W.Row v p.val.1) :=
  CutProfile.embed (B.viewAt d.physical v p.val.1 p.val.2)
    (fun i => x (B.fields d.physical v p.val.1 p.val.2 i))

theorem registered (x : (d.region v p).Word) :
    let T := d.profile v p
    let s := W.retainedAt f v p.val.1
    let R := W.compatibleSet f v p.val.1 T.ready
    let V := fun i => (rowFrame F v p.val.1 i).val
    let y := d.coordinate v p x
    g v ((d.region v p).row x) =
      (T.c⁻¹ * (Ready.Retained.sliceFrame s V *ᵥ R.registered T.Q T.z) (fun i => y i.val)) *
        ∏ j : T.ready.LeftOut s,
          Ready.Retained.moved T.Q V j.val (y j.val.val.1) (y j.val.val.2) := by
  let T := d.profile v p
  have he : g v ((d.region v p).row x) = ket F f v p.val.1 (d.coordinate v p x) :=
    B.represented_at d.physical v p.val.1 p.val.2 (g v) (d.agrees v) x
  exact he.trans ((W.compatibleSet f v p.val.1 T.ready).rotated_smul T.Q T.z T.nz
    (fun i => (rowFrame F v p.val.1 i).val) (d.coordinate v p x))

def retainedCell (i : W.retainedAt f v p.val.1) :
    W.Row v p.val.1 i.val ≃ (d.region v p).Vec (B.fields d.physical v p.val.1 p.val.2 i.val) :=
  let b := B.viewAt d.physical v p.val.1 p.val.2 i.val
  { toFun := fun y => b.symm ⟨y,retained_constant d.physical d.available A v p.val.1
      i.val i.property y (p.val.2 i.val)⟩
    invFun := fun z => (b z).val
    left_inv := fun _ => congrArg Subtype.val (b.apply_symm_apply _)
    right_inv := fun z => b.symm_apply_apply z }

theorem retained_coord (x : (d.region v p).Word) (i : W.retainedAt f v p.val.1) :
    d.coordinate v p x i.val =
      (d.retainedCell v p i).symm (x (B.fields d.physical v p.val.1 p.val.2 i.val)) := rfl

end Source
end Plan.Viewed
end Holant.Pauli.Sites.Selection
