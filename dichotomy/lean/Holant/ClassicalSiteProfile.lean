import Holant.ClassicalArrayReady
import Holant.ClassicalGridCapacity
import Holant.ClassicalPanelSites

/-!
# Bounded registers and slot grids on both ends of every physical edge

We choose the entire profile once at the source of an edge. Duality
then transports its scalar labels, virtual spaces, and factor tests to
the target. The target need not belong to a distinct vertex.
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

structure Profile (p : Σ v, I v) where
  J : Type
  [labels : Fintype J]
  E : J → Op (B p)
  L : Grid E
  panel : Panel S (N.position p) (N.active p) E
  gates : ∀ s, ((N.position p).pair (N.position p)).Allows S (L.gate s)
  capacity : Fintype.card L.I ≤ Fintype.card (B p)

attribute [instance] Profile.labels

variable {N} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}

def Profile.Qualified (W : N.Profile p) (A : Audience α D) (R : ∀ p, Placement α D (B p)) :=
  Licensed A (R p) S (N.position p) (N.active p) W.E ∧
    W.L.Minimal (Grid.allowed (N.position p) S A (R p))

theorem Profile.size (W : N.Profile p) : Fintype.card W.J ≤ Fintype.card (B p) :=
  W.panel.sectors.bound

variable (N)

theorem active_dual (t : N.Sources) :
    mirror (N.e t.val) (N.active t.val) = N.active (N.σ t.val) := by
  change mirror _ _ = (N.oriented (N.σ t.val)).inc * (N.oriented (N.σ t.val)).incᴴ
  rw [N.oriented_dual]
  exact (reverse_proj (N.e t.val) (N.inclusion t.val)).symm

variable {N} {t : N.Sources}

def Profile.reverse (W : N.Profile t.val) : N.Profile (N.σ t.val) where
  J := W.J
  E j := mirror (N.e t.val) (W.E j)
  L := W.L.turn (e := N.e t.val) (fun _ => rfl)
  panel := N.active_dual t ▸ W.panel.turn (N.dual t.val)
  gates s := by
    change Finset W.L.I at s
    erw [W.L.gate_turn]
    have hg := allows_dual (W.gates s)
    rw [Physical.dual_pair] at hg
    exact ((N.dual t.val).inverse.parallel (N.dual t.val).inverse).move hg
  capacity := W.capacity.trans_eq (Fintype.card_congr (N.e t.val))

theorem Profile.Qualified.reverse {W : N.Profile t.val} (h : W.Qualified A R)
    (ha : A.DualAt (R t.val) (R (N.σ t.val)) (N.e t.val))
    (hb : A.DualAt (R (N.σ t.val)) (R t.val) (N.e t.val).symm) :
    (W.reverse (t := t)).Qualified A R := by
  refine ⟨?_,h.2.turn (fun _ => rfl) (N.dual t.val) ha hb⟩
  rw [← N.active_dual]
  exact h.1.turn (N.dual t.val) ha hb

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)] (N)

theorem choose_profile (H : Physical S) (h : A.single (R p) (N.active p))
    (hw : A.double (R p) (flipGate (Equiv.prodComm (B p) (B p)))) :
    ∃ W : N.Profile p, W.Qualified A R := by
  have hi : N.active p * N.active p = N.active p := by
    have he : (N.inclusion p)ᴴ * N.inclusion p = 1 := (N.oriented p).iso
    rw [active,Matrix.mul_assoc,← Matrix.mul_assoc (N.inclusion p)ᴴ,he,Matrix.one_mul]
  have hg : RegisterAt A (R p) S (N.position p) (N.active p) (fun _ : Unit => N.active p) :=
    ⟨Conditional.singleton (N.supports_rho p).hermitian hi (N.active_ne p) (N.oriented p).gate,
      fun _ => h⟩
  obtain ⟨J,hJ,E,he⟩ := hg.maximal
  obtain ⟨L,hl,hb⟩ := Grid.bounded H he.toRegisterAt hw
  exact ⟨⟨J,E,L,he.toPanel,fun s => (hl.1.all (Grid.allowed_test he.toRegisterAt) s).1,hb⟩,he,hl⟩

end Sites

end Holant.Pauli

