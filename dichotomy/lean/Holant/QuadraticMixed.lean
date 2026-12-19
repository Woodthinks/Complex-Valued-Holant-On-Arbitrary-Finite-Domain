import Holant.QuadraticLineTable

/-!
# Registered graphs with a separate group on each wire

The incidence equivalence assigns every position to one end of a wire.
Each edge has its own group, character labels and Pauli resolution.
Reindexing the two layers of the contraction uses dependent functions.
-/

set_option autoImplicit false

namespace Holant.Quadratic

namespace Mixed

open Resolution

variable {v n : ℕ} {r : Fin v → ℕ}

/-- The second index of an oriented end records the choice of transpose. -/
abbrev Wiring (r : Fin v → ℕ) (n : ℕ) :=
  (Σ a, Fin (r a)) ≃ (Σ _ : Fin n, Bool)

variable (p : Wiring r n) {D L : Fin n → Type} {K : Type} [Field K]

abbrev Port (D : Fin n → Type) (a : Fin v) (j : Fin (r a)) := D (p ⟨a,j⟩).1
abbrev State (D : Fin n → Type) (a : Fin v) := ∀ j, Port p D a j
abbrev Layers (D : Fin n → Type) (a : Fin v) := ∀ j, Port p D a j × Port p D a j

def read (x : ∀ e, D e) (a : Fin v) : State p D a := fun j => x (p ⟨a,j⟩).1

def first {a : Fin v} (x : Layers p D a) : State p D a := fun j => (x j).1
def second {a : Fin v} (x : Layers p D a) : State p D a := fun j => (x j).2

def slots (D : Fin n → Type) : Ends D ≃ ∀ a, Layers p D a :=
  ((Equiv.piCurry (fun e (_ : Bool) => D e × D e)).symm.trans
    (Equiv.piCongrLeft' (fun k : Σ _ : Fin n, Bool => D k.1 × D k.1) p.symm)).trans
      (Equiv.piCurry (fun a j => Port p D a j × Port p D a j))

variable (ket dual : ∀ a, State p D a → K)

def term (x : ∀ e, D e) := ∏ a, ket a (read p x a)

def localEntry (a : Fin v) (x : Layers p D a) :=
  dual a (first p x) * ket a (second p x)

def coefficient (z : Ends D) := ∏ a, localEntry p ket dual a (slots p D z a)

theorem diagonal_entry (u : (∀ e, D e) × (∀ e, D e)) :
    coefficient p ket dual (diag u) = term p dual u.1 * term p ket u.2 := by
  rw [coefficient,term,term,← Finset.prod_mul_distrib]
  rfl

variable [∀ e, Fintype (L e)] [∀ e, DecidableEq (D e)]
  (P : ∀ e, Resolution (D e) (L e) K)

def wire (s : ∀ e, L e) (k : Σ _ : Fin n, Bool) (z : D k.1 × D k.1) :=
  (P k.1).line (s k.1) k.2 z

theorem transfer (s : ∀ e, L e) (z : Ends D) :
    (∏ a, ∏ j, wire P s (p ⟨a,j⟩) (slots p D z a j)) = kernel P z s := by
  have h := Equiv.prod_comp p (fun k => wire P s k (z k.1 k.2))
  rw [Fintype.prod_sigma,Fintype.prod_sigma] at h
  exact h

variable [∀ e, Fintype (D e)]

local instance portFinite (a : Fin v) (j : Fin (r a)) : Fintype (Port p D a j) :=
  inferInstanceAs (Fintype (D (p ⟨a,j⟩).1))

def eval := ∑ x, term p ket x

def observable (s : ∀ e, L e) (a : Fin v) :=
  ∑ x, localEntry p ket dual a x * ∏ j, wire P s (p ⟨a,j⟩) (x j)

theorem expansion (s : ∀ e, L e) :
    (∏ a, observable p ket dual P s a) = doubled P (coefficient p ket dual) s := by
  unfold observable doubled
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (slots p D)
  intro z
  rw [Finset.prod_mul_distrib,transfer]
  rfl

theorem line_sum :
    (∑ s, ∏ a, observable p ket dual P s a) =
      eval p dual * eval p ket * ∏ e, (P e).scale := by
  simp_rw [expansion]
  rw [Resolution.contract,Fintype.sum_prod_type,eval,eval,Finset.sum_mul_sum]
  simp only [diagonal_entry]

end Mixed

end Holant.Quadratic

