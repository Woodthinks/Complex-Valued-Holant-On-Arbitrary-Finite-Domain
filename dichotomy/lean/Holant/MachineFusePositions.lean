import Holant.MachineFuseArm
import Holant.MachineFuseMirror
import Holant.MachineFuseThrough
import Holant.MachineFuseSite

/-!
# Registered positions of an incidence profile

A mark is a property of the original incidence, sector and formal
position. It is independent of the other labels of the current site
and is transported to the opposite incidence by transposition.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {t : N.Sources}

namespace Profile
variable (W : N.Profile p)

def Marked (j : W.J) (i : W.L.I) :=
  ∃ h : History S, h.Registered (N.position p) (Slot.chart (W.L.V j) i)

theorem mirror_mark (W : N.Profile t.val) (j : W.J) (i : W.L.I) :
    (W.reverse (t := t)).Marked j i ↔ W.Marked j i := by
  unfold Marked
  exact exists_congr fun h => History.registered_turn (h := h) (U := Slot.chart (W.L.V j) i) (N.dual t.val)

end Profile

namespace Selection
variable (W : N.Selection) (v : V) (a : W.LabelsAt v)

def keep : Finset (W.Positions v) :=
  Finset.univ.filter fun x => (W.item ⟨v,x.1⟩).Marked (a x.1) x.2

theorem keep_iff (x : W.Positions v) :
    x ∈ W.keep v a ↔ (W.item ⟨v,x.1⟩).Marked (a x.1) x.2 := by
  simp [keep]

variable [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)

omit [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)] in
theorem released (x : W.Positions v) {h : History S}
    (hg : h.Registered (arena (N.P v)) (Slot.chart (W.localChart v a) x)) :
    x ∈ W.keep v a := by
  rcases x with ⟨t,i⟩
  obtain ⟨n,g,T,he,ht⟩ := hg
  apply (W.keep_iff v a _).mpr
  refine ⟨h,n,g,T,he,?_⟩
  apply (History.copied_iff _ _).mpr
  exact Slot.Array.release (P := N.P v) (W.grids v) a t i T.U
    ((History.copied_iff _ _).mp ht)

include H in
theorem gathered (x : W.Positions v) (hx : x ∈ W.keep v a) :
    ∃ h : History S, h.Registered (arena (N.P v)) (Slot.chart (W.localChart v a) x) := by
  rcases x with ⟨t,i⟩
  obtain ⟨h,n,g,T,he,ht⟩ := (W.keep_iff v a _).mp hx
  refine ⟨h.join (W.history H v a),n,g,T,he,?_⟩
  apply (History.copied_iff _ _).mpr
  exact Slot.Array.extend (P := N.P v) (W.grids v) a t i H (W.history H v a).has T.U
    ((History.copied_iff _ _).mp ht)

variable {f : ∀ v, Config (Local I B v) → ℂ} (avail : Available (N.P v) S (f v))
  {c : ℂ} (hr : Ready (c • W.ketAt f v a))

include H avail hr in
theorem along {x y : W.Positions v} (b : hr.Bond x y) (hx : x ∈ W.keep v a) :
    y ∈ W.keep v a := by
  obtain ⟨Q⟩ := b.extract
  obtain ⟨h,hg⟩ := W.gathered v a H x hx
  apply W.released v a
  have hsel := History.selected H (Slot.Array.grid (W.grids v)) a
    (family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors)) (W.history H v a).has y
    (Slot.Array.available (W.grids v) H (fun i => (W.item ⟨v,i⟩).gates) _)
  exact History.over_pair H ((Slot.Array.grid (W.grids v)).iso a) hr
    (W.ketAt_available H v a avail c) Q hsel hg

include H avail hr in
theorem retained : hr.Retained (W.keep v a) where
  free x hx := W.released v a x (W.all_free H v a avail hr x hx)
  pairs q := ⟨W.along v a H avail hr q.property.1,W.along v a H avail hr q.property.1.flip⟩

end Selection
end Holant.Pauli.Sites
