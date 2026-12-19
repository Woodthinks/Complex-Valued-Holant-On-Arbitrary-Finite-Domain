import Holant.ClassicalScanSerial

/-!
# Profiles with fixed and bounded slot addresses
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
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
  {N : Sites S I B} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {t : N.Sources}

structure Numbered (N : Sites S I B) (p : Σ v, I v) where
  U : N.Profile p
  tag : U.L.I → ℕ
  distinct : Function.Injective tag
  range : ∀ i, tag i < Fintype.card U.L.I
  room : Fintype.card U.L.I + U.L.cost ≤ Fintype.card (B p)

namespace Numbered

theorem bounded (L : N.Numbered p) (i : L.U.L.I) :
    L.tag i < Fintype.card (B p) := (L.range i).trans_le L.U.capacity

def reverse (L : N.Numbered t.val) : N.Numbered (N.σ t.val) where
  U := L.U.reverse (t := t)
  tag := L.tag
  distinct := L.distinct
  range := L.range
  room := L.room.trans_eq (Fintype.card_congr (N.e t.val))

theorem back (W : N.Numbered (N.σ t.val)) (h : W.U.Screened A R)
    (ha : A.DualAt (R (N.σ t.val)) (R t.val) (N.e t.val).symm) :
    ∃ U : N.Numbered t.val, U.U.Screened A R ∧ U.reverse (t := t) = W := by
  obtain ⟨U,hu,he⟩ := h.back ha
  rcases W with ⟨W,tag,hd,hr,hc⟩
  change U.reverse (t := t) = W at he
  subst W
  refine ⟨⟨U,tag,hd,hr,hc.trans_eq (Fintype.card_congr (N.e t.val)).symm⟩,hu,rfl⟩

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]

def atomic (H : Physical S) {J : Type} [Fintype J] {E : J → Op (B p)}
    (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (ht : A.double (R p) (flipGate (Equiv.prodComm (B p) (B p)))) : N.Numbered p where
  U := Profile.atomic H (R := R) hr ht
  tag := fun _ => 0
  distinct := by change Function.Injective (fun _ : Unit => (0 : ℕ)); exact Function.injective_of_subsingleton _
  range := fun _ => by change 0 < Fintype.card Unit; exact Fintype.card_pos
  room := by
    apply Grid.atomic_room hr.sectors
    by_contra! h
    have ht' := hr.total
    rw [Fintype.sum_empty] at ht'
    exact N.active_ne p ht'.symm

omit [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)] in
theorem budget (L : N.Numbered p) {i : L.U.L.I} (U : Grid.Cut L.U.L i)
    (hs : U.nextGrid.cost < L.U.L.cost) :
    Fintype.card U.nextGrid.I + U.nextGrid.cost ≤ Fintype.card (B p) := by
  change Fintype.card (added i) + _ ≤ _
  rw [added_card]
  have h := L.room
  omega

def factor (L : N.Numbered p) (h : L.U.Screened A R) {i : L.U.L.I}
    (U : Grid.Cut L.U.L i)
    (hu : U.nextGrid.Ready (Grid.allowed (N.position p) S A (R p)))
    (hs : U.nextGrid.cost < L.U.L.cost) : N.Numbered p where
  U := ⟨L.U.J, L.U.E,U.nextGrid,L.U.panel,fun s => (hu.all (Grid.allowed_test h.1) s).1,
    (Nat.le_add_right _ _).trans (L.budget U hs)⟩
  tag := childTag i L.tag
  distinct := childTag_injective i L.distinct L.range
  range := childTag_bound i L.range
  room := L.budget U hs

end Numbered

structure Scan (N : Sites S I B) where
  slot : ∀ p, N.Numbered p
  dual : ∀ t : N.Sources, slot (N.σ t.val) = (slot t.val).reverse (t := t)

def Scan.selection (W : N.Scan) : N.Selection where
  item p := (W.slot p).U
  dual t := congrArg Numbered.U (W.dual t)

end Sites

end Holant.Pauli

