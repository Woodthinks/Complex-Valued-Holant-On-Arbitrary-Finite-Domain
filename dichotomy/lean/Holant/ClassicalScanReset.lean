import Holant.ClassicalScanSize
import Holant.ClassicalScanReplace

/-!
# Legal complex profiles for label resets and factor refinements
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

variable {J : Type} [Fintype J] {E : J → Op (B p)}
    [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]

def Profile.compressed (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (L : Grid E) (hl : L.Ready (Grid.allowed (N.position p) S A (R p))) :
    N.Profile p :=
  ⟨J,E,L.trim,hr.toPanel,fun s => (hl.trim.all (Grid.allowed_test hr) s).1,
    L.trim_bound.trans (L.cost_bound hr.sectors)⟩

omit [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)] in
theorem Profile.compressed_screened (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (L : Grid E) (hl : L.Ready (Grid.allowed (N.position p) S A (R p))) :
    (compressed (R := R) hr L hl).Screened A R := ⟨hr,hl.trim⟩

def Profile.atomic (H : Physical S)
    (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (ht : A.double (R p) (flipGate (Equiv.prodComm (B p) (B p)))) : N.Profile p :=
  ⟨J,E,Grid.atomic hr.sectors.basis,hr.toPanel,
    fun s => ((Grid.initial H hr ht).all (Grid.allowed_test hr) s).1,
    by change Fintype.card Unit ≤ Fintype.card (B p); rw [Fintype.card_unit]; exact Fintype.card_pos⟩

theorem Profile.atomic_screened (H : Physical S)
    (hr : RegisterAt A (R p) S (N.position p) (N.active p) E)
    (ht : A.double (R p) (flipGate (Equiv.prodComm (B p) (B p)))) :
    (atomic H (R := R) hr ht).Screened A R := ⟨hr,Grid.initial H hr ht⟩

end Sites

end Holant.Pauli

