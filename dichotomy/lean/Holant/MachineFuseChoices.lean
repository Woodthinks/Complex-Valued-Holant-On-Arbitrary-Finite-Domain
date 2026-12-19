import Holant.MachineFusePositions
import Holant.MachineFuseJoint

/-!
# Coherent choices of projective bases

A profile can be equipped with any physically witnessed basis on
each marked position. Choose the source profile once and use its
transpose on the opposite incidence. Each local branch then satisfies
the product-line test in these very bases.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Oracle.Chart.Weyl
open scoped Kronecker Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {t : N.Sources}

namespace Profile

structure Packet (W : N.Profile p) (j : W.J) (i : W.L.I) where
  n : ℕ
  [group : AddCommGroup (Fin n)]
  T : Projective (W.L.T j i) (Fin n)
  size : n = Fintype.card (W.L.T j i) ^ 2
  physical : ∃ h : History S, h.Copies (N.position p)
    (fun a => action (Slot.chart (W.L.V j) i) (T.U a))

attribute [instance] Packet.group

variable (W : N.Profile p)

def recover (j : W.J) (i : W.L.I) (hm : W.Marked j i) : W.Packet j i :=
  Classical.choice (by
    obtain ⟨h,n,g,T,size,ht⟩ := hm
    exact ⟨⟨n,T,size,⟨h,(History.copied_iff _ _).mp ht⟩⟩⟩)

abbrev Packets := ∀ j i, W.Marked j i → W.Packet j i

def reflect (W : N.Profile t.val) (F : W.Packets) :
    (W.reverse (t := t)).Packets := by
  intro j i h
  change W.J at j
  change W.L.I at i
  let a := F j i ((W.mirror_mark (t := t) j i).mp h)
  let _ := a.group
  refine ⟨a.n,a.T.transposed,a.size,?_⟩
  obtain ⟨L,he⟩ := a.physical
  exact ⟨L,(History.copies_turn (h := L) (U := Slot.chart (W.L.V j) i) (N.dual t.val) a.T).mpr he⟩

end Profile

namespace Selection
variable (W : N.Selection)

abbrev Registering := ∀ p, (W.item p).Packets

def Agrees (F : W.Registering) :=
  ∀ t : N.Sources, HEq (F (N.σ t.val)) ((W.item t.val).reflect (t := t) (F t.val))

theorem register_all : ∃ F : W.Registering, W.Agrees F := by
  let U := fun t : N.Sources => (W.item t.val).recover
  let L : ∀ q : N.Sources ⊕ N.Sources, (W.item (N.sides q)).Packets
    | .inl t => U t
    | .inr t => (W.dual t).symm ▸ (W.item t.val).reflect (t := t) (U t)
  let F := Equiv.piCongrLeft (fun p => (W.item p).Packets) N.sides L
  have hq (q : N.Sources ⊕ N.Sources) : F (N.sides q) = L q :=
    congrFun ((Equiv.piCongrLeft (fun p => (W.item p).Packets) N.sides).symm_apply_apply L) q
  refine ⟨F,?_⟩
  intro t
  have h1 : F t.val = U t := hq (.inl t)
  have h2 : F (N.σ t.val) = L (.inr t) := hq (.inr t)
  rw [h1,h2]
  exact eqRec_heq _ _

variable {W} (F : W.Registering) (v : V) (a : W.LabelsAt v)

abbrev here (x : W.keep v a) :=
  F ⟨v,x.val.1⟩ (a x.val.1) x.val.2 ((W.keep_iff v a x.val).mp x.property)

variable [∀ p, DecidableEq (B p)] [DecidableEq D] [Nonempty D] (H : Physical S)

include H in
theorem project (x : W.keep v a) :
    ∃ h : History S, h.Copies (arena (N.P v))
      (fun j => action (Slot.chart (W.localChart v a) x.val) ((here F v a x).T.U j)) := by
  obtain ⟨h,he⟩ := (here F v a x).physical
  exact ⟨_,Slot.Array.extend (P := N.P v) (W.grids v) a x.val.1 x.val.2 H
    (W.history H v a).has (here F v a x).T.U he⟩

variable {f : ∀ v, Config (Local I B v) → ℂ} (avail : Available (N.P v) S (f v))
  {c : ℂ} {hr : Ready (c • W.ketAt f v a)}

include H avail in
theorem complete_test (Q : hr.Family) {z : Config (W.Row v a)}
    (hz : (c • W.ketAt f v a) z ≠ 0) :
    let r := W.retained v a H avail hr
    ProductTest (D := fun i : W.keep v a => W.Row v a i.val)
      (fun i => (here F v a i).T.lineProjector)
      (r.registered Q z) (r.mass Q • star (r.registered Q z)) := by
  let _ : ∀ i : W.keep v a, AddCommGroup (Fin (here F v a i).n) := fun i => (here F v a i).group
  exact History.joint_test (I := W.Positions v) (B := W.Row v a) (V := W.localChart v a)
    (f := c • W.ketAt f v a) (h := W.history H v a) (P := arena (N.P v))
    (e := hr) (z := z) H (G := fun i : W.keep v a => Fin (here F v a i).n)
    (s := W.keep v a) (fun i => (here F v a i).T) ((Slot.Array.grid (W.grids v)).iso a)
    (W.ketAt_available H v a avail c) (project F v a H) (W.retained v a H avail hr) Q hz

end Selection
end Holant.Pauli.Sites
