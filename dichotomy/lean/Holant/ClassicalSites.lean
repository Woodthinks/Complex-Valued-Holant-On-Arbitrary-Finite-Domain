import Holant.ClassicalStage

/-!
# The incidence data of a balanced product

An edge identifies two alphabets in opposite variances. Sites are
allowed to have repeated colours or loops. Balance is homogeneous:
each incidence marginal agrees up to scale with the transposed
opposite marginal in the identified coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Bundle C} (S : Set (Gate A D))
  (I : V → Type) [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (B : (Σ v, I v) → Type) [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]

abbrev Local (v : V) (i : I v) := B ⟨v,i⟩

abbrev LocalKet := ∀ v, Change.Config (Local I B v) → ℂ

def marginal (ket : LocalKet I B) (p : Σ v, I v) : Op (B p) :=
  Change.reduced (ket p.1) (Change.Bundle.one (Local I B p.1) p.2)

structure Sites where
  σ : Equiv.Perm (Σ v, I v)
  invol : Function.Involutive σ
  free : ∀ p, σ p ≠ p
  e : ∀ p, B p ≃ B (σ p)
  cycle : ∀ p x, HEq (e (σ p) (e p x)) x
  P : ∀ v i, Placement C D (B ⟨v,i⟩)
  dual : ∀ p, Placement.Order (P p.1 p.2).dual (P (σ p).1 (σ p).2) (e p)
  ket : LocalKet I B
  live : ∀ v, ket v ≠ 0
  available : ∀ v, Assembly.Available (P v) S (ket v)
  balanced : ∀ p, ∃ c : ℂ, c ≠ 0 ∧
    ((marginal I B ket (σ p)).submatrix (e p) (e p))ᵀ = c • marginal I B ket p

namespace Sites

variable {S I B} (N : Sites S I B)

abbrev position (p : Σ v, I v) := N.P p.1 p.2
abbrev rho (p : Σ v, I v) := marginal I B N.ket p

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]

theorem stage (H : Physical S) (v : V) :
    ∃ c : ℂ, c ≠ 0 ∧ Assembly.Stage (N.P v) S (c • N.ket v) := by
  obtain ⟨c,hc,hn⟩ := Assembly.normalize (N.live v)
  exact ⟨c,hc,((N.available v).scale c).stage H hn⟩

end Sites

end Holant.Pauli

