import Holant.ClassicalProbeAll

/-!
# One selected grid for all good residue contexts

No selected register depends on the place. Each arithmetic audience
is a subfamily of the audience used to make the complex selection.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra Filtration.ReplayOp

variable {α C D V J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (fun _ : I v => D) → ℂ}
  {A : Audience (Σ v, I v) D} {pin : (Σ v, I v) ≃ J × Bool}
  {n : ℕ} {Z : Set ℂ} {k : Type} [Field k] {v : Holant.Descent.Place k}

theorem Observes.of_readable
    (hs : ∀ p, pin (N.σ p) = ((pin p).1,!(pin p).2))
    (he : ∀ p, N.e p = Equiv.refl D)
    (hz : Filtration.Spectra.Good (Filtration.ReplayOp.Good v) (Mass.scan n Z))
    (ha : Readable pin v f A) :
    N.Observes f n Z A (Filtration.ReplayOp.position D) where
  read := by
    intro u i W hw
    obtain ⟨T,⟨⟨hh,ht⟩,hr⟩,hu⟩ := ha.local_test u i W hw
    exact ⟨T,⟨hh.symm ▸ hz,ht,hr⟩,hu⟩
  full _ := ha.full _
  along t := by rw [he]; exact ha.dual _ _ (hs _)
  back t := by
    rw [he]
    apply ha.dual
    rw [hs]
    simp

namespace Selection

theorem ReplayedAt.readable {W : N.Selection}
    (h : W.ReplayedAt (N.observers f n Z (Filtration.ReplayOp.position D))
      (Filtration.ReplayOp.position D) f)
    (hs : ∀ p, pin (N.σ p) = ((pin p).1,!(pin p).2))
    (he : ∀ p, N.e p = Equiv.refl D)
    (hz : Filtration.Spectra.Good (Filtration.ReplayOp.Good v) (Mass.scan n Z))
    (ha : Readable pin v f A) (p : Σ u, I u) :
    (∀ j, A.single (Filtration.ReplayOp.position D p) ((W.item p).E j)) ∧
      ∀ s, A.double (Filtration.ReplayOp.position D p) ((W.item p).L.gate s) := by
  have hb := Observes.of_readable hs he hz ha
  have hq := h.qualified p
  exact ⟨fun j => hb.take_one (hq.1.has j),
    fun s => hb.take_two ((hq.2.1.all (Grid.allowed_test hq.1.toRegisterAt) s).2)⟩

end Selection

end Sites

end Holant.Pauli

