import Holant.ClassicalMassAxis

/-!
# The spectrum of a position at a licensed vertex

The grouped marginal is a product up to one scalar, as follows from
the physical exchange gates. This puts every individual slot spectrum
in a finite set determined by the one-incidence data.
-/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra

variable {X J' : Type} [Fintype X] [Fintype J'] {E' : J' → Op X}

omit [Fintype J'] in
theorem width (L : Grid E') (a : J') : Fintype.card (Config (L.T a)) ≤ Fintype.card X := by
  rw [← Matrix.rank_one (R := ℂ) (n := Config (L.T a)),← L.iso]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {E : ∀ i, J i → Op (B i)} (L : ∀ i, Grid (E i))
  {f : Config B → ℂ} {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {R : ∀ i, Placement α D (B i)}
  {K : ∀ i, Op (B i)} {A : Audience α D} {Z : Set ℂ} {n : ℕ}

theorem position_in (H : Physical S) (hf : Available P S f)
    (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hg : ∀ t s, ((P t).pair (P t)).Allows S ((L t).gate s))
    (hr : Supports A R E f)
    (a : Config J) (hn : localKet L f a ≠ 0)
    (hl : ∀ t, In Z (reduced (project E f a) (Change.Bundle.one B t)))
    (hx : ∀ t, Fintype.card (B t) ≤ n) (j : Positions L) :
    In (base n Z) (reduced (localKet L f a) (Change.Bundle.one (Row L a) j)) := by
  obtain ⟨t,i⟩ := j
  have ht := hl t
  rw [project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
    (fun u => (L u).iso _) (fun u => (L u).supp _) t] at ht
  have hu : In Z (reduced (Filtration.Positive.groupedKet L f a)
      (Change.Bundle.one (Grouped L a) t)) :=
    (embedding ((L t).iso (a t)) (reduced_psd _ _)).mp ht
  obtain ⟨b,hb,he⟩ := Filtration.Positive.licensed_scale L a t H hf h hs (hr t) hn
  obtain ⟨z,M,hm,_,hm',_⟩ := Filtration.Positive.incidence (L t) H
    (reduced_psd f (Change.Bundle.one B t)) ((single P t).marginal hf) (h t).sectors
    (h t).gate ((h t).total.symm ▸ hs t) (fun k => hg t {k}) (a t)
  have hp : reduced (Filtration.Positive.groupedKet L f a) (Change.Bundle.one (Grouped L a) t) =
      (b⁻¹ * z) • Change.kron M := by
    rw [mul_smul,← hm',he,inv_smul_smul₀ hb.ne']
  rw [hp] at hu
  rw [Filtration.Positive.read_slot,hp,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply,
    left_smul,Filtration.Positive.slot_trace,smul_smul]
  exact factor_spectrum (fun k => (hm k).posSemidef) hu i
    ((Fintype.card_le_of_surjective _ (Change.Bundle.view ((L t).T (a t)) (Other i)).onto).trans
      ((width (L t) (a t)).trans (hx t)))

end Mass

end Holant.Pauli

