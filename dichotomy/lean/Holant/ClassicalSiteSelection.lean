import Holant.ClassicalSiteProfile

/-!
# Choosing compatible maximal profiles

An auxiliary audience can track arithmetic recovery on a cover. The
empty audience gives the ordinary structural theorem without arithmetic
assumptions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay.Audience

def empty (C D : Type) : Audience C D where
  ctx _ := ∅

theorem free {C D X : Type} (P : Placement C D X) (M : Op X) :
    (empty C D).single P M := fun _ h => False.elim h

theorem unrestricted {C D X : Type} (P : Placement C D X) (M : Op (X × X)) :
    (empty C D).double P M := fun _ h => False.elim h

theorem opposite {C D X Y : Type} (P : Placement C D X) (Q : Placement C D Y) (e : X ≃ Y) :
    (empty C D).DualAt P Q e := ⟨fun _ => free _ _,fun _ => unrestricted _ _⟩

end Replay.Audience

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

structure Selection where
  item : ∀ p, N.Profile p
  dual : ∀ t : N.Sources, item (N.σ t.val) = (item t.val).reverse (t := t)

variable {N} {A : Audience α D} {R : ∀ p, Placement α D (B p)}

def Selection.Qualified (W : N.Selection) (A : Audience α D)
    (R : ∀ p, Placement α D (B p)) : Prop :=
  ∀ p, (W.item p).Qualified A R

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)] (N)

theorem selection (H : Physical S) (h : ∀ p, A.single (R p) (N.active p))
    (hw : ∀ p, A.double (R p) (flipGate (Equiv.prodComm (B p) (B p))))
    (ha : ∀ t : N.Sources, A.DualAt (R t.val) (R (N.σ t.val)) (N.e t.val))
    (hb : ∀ t : N.Sources, A.DualAt (R (N.σ t.val)) (R t.val) (N.e t.val).symm) :
    ∃ W : N.Selection, W.Qualified A R := by
  choose U hu using fun t : N.Sources => N.choose_profile H (R := R) (h t.val) (hw t.val)
  let L : ∀ t : N.Sources ⊕ N.Sources, N.Profile (N.sides t)
    | .inl t => U t
    | .inr t => (U t).reverse (t := t)
  let Q := Equiv.piCongrLeft N.Profile N.sides L
  have hq (t : N.Sources ⊕ N.Sources) : Q (N.sides t) = L t :=
    congrFun ((Equiv.piCongrLeft N.Profile N.sides).symm_apply_apply L) t
  have hd (t : N.Sources) : Q (N.σ t.val) = (Q t.val).reverse (t := t) := by
    have he : Q t.val = U t := hq (.inl t)
    rw [he]
    exact hq (.inr t)
  refine ⟨⟨Q,hd⟩,fun p => ?_⟩
  change (Q p).Qualified A R
  obtain ⟨u,rfl⟩ := N.sides.surjective p
  rw [hq]
  cases u with
  | inl t => exact hu t
  | inr t => exact (hu t).reverse (t := t) (ha t) (hb t)

theorem ordinary_selection (H : Physical S) :
    ∃ W : N.Selection, W.Qualified (Audience.empty C D) N.position :=
  N.selection H (fun _ => Audience.free _ _) (fun _ => Audience.unrestricted _ _)
    (fun _ => Audience.opposite _ _ _) (fun _ => Audience.opposite _ _ _)

end Sites

end Holant.Pauli

