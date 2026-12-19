import Holant.MachineRegisterPartition
import Holant.MachineRelayFound
import Holant.ChannelFlagSlotLabels

/-!
# The retained factor of a physical fine row

A terminal section of the propagated slots may include some of the
pure pairs. The tensor presented to the Pauli solver is any nonzero
generator of the primal slices with the other slots fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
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



open Oracle.Chart Ready.Retained Assembly Change.Bundle
variable {f : Channel.Filtration.Physical.Input ℂ D I}
  (J : W.Registering) (avail : ∀ v, Available (N.P v) S (f v))
  (hs : ∀ i : W.retainedAt f v a, ∀ z, Mark A v a i.val z = l i.val)
  {O Ω : Type} [CommRing O] [Field Ω] {φ : O →+* ℂ} {ρ : O →+* Ω}
  {g k : Local.Data O (I v) D}

def sections (hs : ∀ i : W.retainedAt f v a, ∀ z, Mark A v a i.val z = l i.val) :
    (Others (W.retainedAt f v a) (Mark A v a) l × Slice (W.Row v a) (W.retainedAt f v a)) ≃
      (B.fine H v a l).Word :=
  (Ready.Retained.partition hs).trans (B.rows H v a l)

theorem section_word (y : Others (W.retainedAt f v a) (Mark A v a) l)
    (x : Slice (W.Row v a) (W.retainedAt f v a)) :
    (B.fine H v a l).row (B.sections H v a l hs (y,x)) = B.word v a (atRow hs y x) :=
  B.row_eq H v a l (Ready.Retained.partition hs (y,x))

theorem residue_factor {c : ℂ} {hr : Ready (c • W.ketAt f v a)}
    (Q : hr.Family) {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0)
    (hu : Function.Injective φ) (unit : ∀ z, ρ z ≠ 0 → IsUnit z)
    (hf : ∀ x, φ (g (B.word v a x)) = (Spin.M B.U v *ᵥ f v) (B.word v a x))
    (hd : ∀ x, φ (k (B.word v a x)) = star ((Spin.M B.U v *ᵥ f v) (B.word v a x)))
    (mass : ρ ((B.fine H v a l).mass g k) ≠ 0)
    {M : ∀ i : W.retainedAt f v a, Fin (siteBasis J H avail v a i).n →
      Relay.Label (W.Row v a i.val) Ω}
    (hp : ∀ i j, Relay.Source φ ρ (RingHom.id Ω)
      ((siteBasis J H avail v a i).T.changed
        (rowFrame F v a i.val).val (rowFrame F v a i.val).valᴴ j) (M i j))
    {t : Slice (W.Row v a) (W.retainedAt f v a) → Ω}
    (p : ∀ y : Others (W.retainedAt f v a) (Mark A v a) l, ∃ b : Ω,
      (fun x => ρ (g (B.word v a (atRow hs y x)))) = b • t) :
    Weyl.Tested (D := fun i : W.retainedAt f v a => W.Row v a i.val) M t := by
  let _ : ∀ i : W.retainedAt f v a, AddCommGroup (Fin (siteBasis J H avail v a i).n) :=
    fun i => (siteBasis J H avail v a i).group
  let r := W.compatibleSet f v a hr
  let U := fun i => (rowFrame F v a i).val
  apply Projective.residue_fine (D := fun i : W.retainedAt f v a => W.Row v a i.val)
    (G := fun i : W.retainedAt f v a => Fin (siteBasis J H avail v a i).n)
    (fun i => (siteBasis J H avail v a i).T) hu unit (B.sections H v a l hs) mass
    (least_test J H avail v a Q hz) (r.norm Q hz)
    (fun i => rot_right (rowFrame F v a i.val)) (fun i => rot_left (rowFrame F v a i.val))
    _ _ hp
  · intro y
    simp only [B.section_word]
    exact p y
  · intro y
    simp only [B.section_word,hf,B.word_entry]
    exact r.primary hs Q z hz U y
  · intro y
    simp only [B.section_word,hd,B.word_entry]
    exact r.dual hs Q z hz U y

end Plan.Viewed
end Holant.Pauli.Sites.Selection
