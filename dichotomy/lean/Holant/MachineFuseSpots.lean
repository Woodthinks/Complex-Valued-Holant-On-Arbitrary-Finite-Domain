import Holant.MachineFuseChoices
import Holant.MachineFuseReach

/-!
# Propagation on incidence, sector and position triples

There is one finite graph for all local histories. Its sources are
unpaired occurrences. Its steps are changes to the opposite incidence
and compatible pure pairs. Only the least closed subset is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Propagation
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {t : N.Sources}

namespace Profile
abbrev Point (U : N.Profile p) := U.J × U.L.I

def flip (t : N.Sources) {U : N.Profile t.val} {W : N.Profile (N.σ t.val)}
    (e : W = U.reverse (t := t)) : U.Point ≃ W.Point :=
  e.symm ▸ Equiv.refl _

theorem flip_mark (t : N.Sources) {U : N.Profile t.val} {W : N.Profile (N.σ t.val)}
    (e : W = U.reverse (t := t)) (a : U.Point) :
    W.Marked (flip t e a).1 (flip t e a).2 ↔ U.Marked a.1 a.2 := by
  subst W
  exact U.mirror_mark a.1 a.2

end Profile

namespace Selection
variable (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ)
abbrev Point := Σ p, (W.item p).Point

def point (v : V) (a : W.LabelsAt v) (i : W.Positions v) : W.Point :=
  ⟨⟨v,i.1⟩,a i.1,i.2⟩

def witnessed (x : W.Point) := (W.item x.1).Marked x.2.1 x.2.2

def acrossEdge (x y : W.Point) :=
  ∃ (t : N.Sources) (u : (W.item t.val).Point),
    x = ⟨t.val,u⟩ ∧ y = ⟨N.σ t.val,Profile.flip t (W.dual t) u⟩

theorem edge_marks {x y : W.Point} (g : W.acrossEdge x y) :
    W.witnessed x ↔ W.witnessed y := by
  obtain ⟨t,u,rfl,rfl⟩ := g
  exact (Profile.flip_mark t (W.dual t) u).symm

def starts (x : W.Point) :=
  ∃ (v : V) (a : W.LabelsAt v) (c : ℂ) (hr : Ready (c • W.ketAt f v a))
    (i : W.Positions v), hr.Free i ∧ x = W.point v a i

def link (x y : W.Point) :=
  W.acrossEdge x y ∨ W.acrossEdge y x ∨
  ∃ (v : V) (a : W.LabelsAt v) (c : ℂ) (hr : Ready (c • W.ketAt f v a))
    (i j : W.Positions v), hr.Bond i j ∧ x = W.point v a i ∧ y = W.point v a j

def hit : W.Point → Prop := closure (W.starts f) (W.link f)
def retainedAt (v : V) (a : W.LabelsAt v) :=
  Finset.univ.filter (fun i => W.hit f (W.point v a i))

theorem retained_iff (v : V) (a : W.LabelsAt v) (i : W.Positions v) :
    i ∈ W.retainedAt f v a ↔ W.hit f (W.point v a i) := by simp [retainedAt]

theorem hit_edge {x y : W.Point} (g : W.acrossEdge x y) :
    W.hit f x ↔ W.hit f y :=
  ⟨fun e => (closed (W.starts f) (W.link f)).2 _ _ e (.inl g),
    fun e => (closed (W.starts f) (W.link f)).2 _ _ e (.inr (.inl g))⟩

theorem compatibleSet (v : V) (a : W.LabelsAt v) {c : ℂ}
    (hr : Ready (c • W.ketAt f v a)) : hr.Retained (W.retainedAt f v a) where
  free i hi := (W.retained_iff f v a i).mpr
    ((closed (W.starts f) (W.link f)).1 _ ⟨v,a,c,hr,i,hi,rfl⟩)
  pairs q := by
    rw [W.retained_iff,W.retained_iff]
    have ht := (closed (W.starts f) (W.link f)).2
    exact ⟨fun g => ht _ _ g (.inr (.inr ⟨v,a,c,hr,_,_,q.property.1,rfl,rfl⟩)),
      fun g => ht _ _ g (.inr (.inr ⟨v,a,c,hr,_,_,q.property.1.flip,rfl,rfl⟩))⟩

variable [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)
  (avail : ∀ v, Available (N.P v) S (f v))

include H avail in
theorem reachable : Closed (W.starts f) (W.link f) W.witnessed := by
  constructor
  · rintro _ ⟨v,a,c,hr,i,hf,rfl⟩
    exact (W.keep_iff v a i).mp
      (W.released v a i (W.all_free H v a (avail v) hr i hf))
  intro x y h e
  rcases e with g|g|⟨v,a,c,hr,i,j,hb,rfl,rfl⟩
  · exact (W.edge_marks g).mp h
  · exact (W.edge_marks g).mpr h
  exact (W.keep_iff v a j).mp (W.along v a H (avail v) hr hb ((W.keep_iff v a i).mpr h))

include H avail in
theorem contains (v : V) (a : W.LabelsAt v) :
    W.retainedAt f v a ⊆ W.keep v a := by
  intro i hi
  exact (W.keep_iff v a i).mpr
    (least (W.starts f) (W.link f) (W.reachable f H avail) _ _ ((W.retained_iff f v a i).mp hi))

end Selection
end Holant.Pauli.Sites
