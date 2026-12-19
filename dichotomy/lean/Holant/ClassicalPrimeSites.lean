import Holant.ClassicalPrime

/-!
# Terminal components in the incidence grid

A physical alphabet of at most three symbols has only prime or
one-dimensional parent blocks. The same criterion applies to arbitrary
alphabets after the actual sector refinement.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Sites

open Conditional Change Center Assembly

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  (N : Sites S I B)

theorem selected_le (v : V) (a : N.LabelsAt v) (i : I v) :
    Fintype.card (N.Selected v a i) ≤ Fintype.card (B ⟨v,i⟩) := by
  have he := Matrix.rank_mul_le_right (N.chosen v a i)ᴴ (N.chosen v a i)
  rw [N.chosen_iso,Matrix.rank_one] at he
  exact he.trans (Matrix.rank_le_card_height _)

variable [DecidableEq D] [Nonempty D] [∀ p, DecidableEq (B p)]

theorem component_ready (H : Physical S) (v : V) (a : N.LabelsAt v)
    (hn : N.localComponent v a ≠ 0)
    (hd : ∀ i, Indivisible (Fintype.card (N.Selected v a i))) :
    ∃ c : ℂ, c ≠ 0 ∧ Ready (c • N.localComponent v a) := by
  obtain ⟨c,hc,hs⟩ := Assembly.normalize hn
  let f := c • N.ket v
  have hu (j : I v) : SupportOf (reduced f (Change.Bundle.one (Local I B v) j))
      (N.active ⟨v,j⟩) := by
    rw [show f = c • N.ket v from rfl,reduced_scale]
    exact scale_support (N.supports_rho ⟨v,j⟩) (mul_ne_zero hc (star_ne_zero.mpr hc))
  have hr : (kron (X := Local I B v) (Y := N.Selected v a) (N.chosen v a))ᴴ *ᵥ f =
      c • N.localComponent v a := by rw [N.table,show f = c • N.ket v from rfl,Matrix.mulVec_smul]
  refine ⟨c,hc,?_⟩
  rw [← hr]
  exact Center.ready (f := f) (P := N.P v) (B := Local I B v) (K := N.Selected v a)
    (J := Local I N.Block v) (W := fun i => N.active ⟨v,i⟩) (E := N.panels v)
    H ((N.available v).scale c) (N.finest v) hu (fun i => N.active_ne ⟨v,i⟩) a
    (N.chosen v a) (N.chosen_iso v a) (N.chosen_proj v a) (hr.symm ▸ hs) hd

theorem small_alphabet (H : Physical S) (v : V) (a : N.LabelsAt v)
    (hn : N.localComponent v a ≠ 0)
    (hd : ∀ i : I v, Fintype.card (B ⟨v,i⟩) ≤ 3) :
    ∃ c : ℂ, c ≠ 0 ∧ Ready (c • N.localComponent v a) := by
  apply N.component_ready H v a hn
  intro i
  have hi := (N.selected_le v a i).trans (hd i)
  have hl := Fintype.card_pos (α := N.Selected v a i)
  have hh : ∀ n : ℕ, 0 < n → n ≤ 3 → Indivisible n := by
    intro n hn h
    have hh : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hh with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr Nat.prime_two
    exact Or.inr Nat.prime_three
  exact hh _ hl hi

end Sites

end Holant.Pauli

