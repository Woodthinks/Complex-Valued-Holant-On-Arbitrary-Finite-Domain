import Holant.ClassicalProbePlace
import Holant.ClassicalScanArray

/-!
# Replay of a refinement produced by local scans

The arithmetic interface uses register and grid membership.
It does not require global extremality of a chosen profile.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra Filtration.ReplayOp

namespace Selection

section
variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {f : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {n : ℕ} {Z : Set ℂ}


def Scanned (W : N.Selection) (A : Audience α D) (R : ∀ p, Placement α D (B p)) : Prop :=
  ∀ p, RegisterAt A (R p) S (N.position p) (N.active p) (W.item p).E ∧
    (W.item p).L.Ready (Grid.allowed (N.position p) S A (R p))

def FullAt (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) : Prop :=
  ∀ v t, Slot.Array.Saturated (W.E v) (f v) t

theorem ReplayedAt.scanned {W : N.Selection} (h : W.ReplayedAt A R f) :
    W.Scanned A R := fun p => ⟨(h.qualified p).1.toRegisterAt,(h.qualified p).2.1⟩

end

variable {α C D V J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (fun _ : I v => D) → ℂ}
  {A : Audience (Σ v, I v) D} {pin : (Σ v, I v) ≃ J × Bool}
  {n : ℕ} {Z : Set ℂ} {k : Type} [Field k] {v : Holant.Descent.Place k}

theorem Scanned.readable {W : N.Selection}
    (h : W.Scanned (N.observers f n Z (Filtration.ReplayOp.position D))
      (Filtration.ReplayOp.position D))
    (hs : ∀ p, pin (N.σ p) = ((pin p).1,!(pin p).2))
    (he : ∀ p, N.e p = Equiv.refl D)
    (hz : Filtration.Spectra.Good (Filtration.ReplayOp.Good v) (Mass.scan n Z))
    (ha : Readable pin v f A) (p : Σ u, I u) :
    (∀ j, A.single (Filtration.ReplayOp.position D p) ((W.item p).E j)) ∧
      ∀ s, A.double (Filtration.ReplayOp.position D p) ((W.item p).L.gate s) := by
  have hb := Observes.of_readable hs he hz ha
  have hq := h p
  exact ⟨fun j => hb.take_one (hq.1.has j),
    fun s => hb.take_two ((hq.2.all (Grid.allowed_test hq.1) s).2)⟩

end Selection

end Sites


end Holant.Pauli

