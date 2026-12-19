import Holant.ClassicalProbeModels

/-!
# A common arithmetic size parameter

The bound only uses the domain size and the fixed maximum vertex
arity. It is independent of the number of vertices in the instance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot Change Assembly Filtration.Spectra

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {f : ∀ v, Config (fun _ : I v => D) → ℂ}
  {b : ℕ} {Z : Set ℂ}

def budget (d b : ℕ) := b + d + b * d + d ^ b + d ^ b * d ^ b

variable [DecidableEq D]

theorem prepare (ha : ∀ v, Available (N.P v) S (f v))
    (hs : ∀ v t, SupportOf (reduced (f v) (Change.Bundle.one (fun _ : I v => D) t))
      (N.active ⟨v,t⟩))
    (hl : ∀ v t, In Z (reduced (f v) (Change.Bundle.one (fun _ : I v => D) t)))
    (hb : ∀ v, Fintype.card (I v) ≤ b) :
    N.Prepared f (budget (Fintype.card D) b) Z := by
  have h (v : V) : Fintype.card (Config (Local I (fun _ => D) v)) ≤ Fintype.card D ^ b := by
    change Fintype.card (I v → D) ≤ _
    rw [Fintype.card_fun]
    exact Nat.pow_le_pow_right Fintype.card_pos (hb v)
  refine ⟨ha,hs,hl,fun v => ?_,fun p => ?_,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · unfold budget
    have := hb v
    omega
  · unfold budget
    omega
  · rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    have hu := Nat.mul_le_mul_right (Fintype.card D) (hb v)
    unfold budget
    omega
  · unfold budget
    have := h v
    omega
  rw [Fintype.card_prod]
  have hu := Nat.mul_le_mul (h v) (h v)
  unfold budget
  omega

end Sites

end Holant.Pauli

