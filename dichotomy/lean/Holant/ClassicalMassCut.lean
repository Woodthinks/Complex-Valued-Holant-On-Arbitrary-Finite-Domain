import Holant.ClassicalMassView
import Holant.ClassicalMassPadding

/-!
# Spectral bounds on the physical cut

The two marginal spectra belong to one finite list depending only on
dimension and the single-position spectral data, including zero rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Slot Slot.Array Replay Filtration.Spectra


def triple (n : ℕ) := Set.image2 (· * ·) (Set.image2 (· * ·) (ranks n) (ranks n)) (ranks n)

def cutList (n : ℕ) (Z : Set ℂ) :=
  Set.image2 (· * ·) (triple n) (insert 0 (Z ∪ jointList n Z))

theorem cutList_finite {Z : Set ℂ} (h : Z.Finite) (n : ℕ) : (cutList n Z).Finite := by
  have h₁ := ranks_finite n
  have h₂ : (triple n).Finite := Set.Finite.image2 _ (Set.Finite.image2 _ h₁ h₁) h₁
  exact Set.Finite.image2 _ h₂ ((h.union (jointList_finite h n)).insert _)

theorem zero_in {X : Type} [Fintype X] [DecidableEq X] {Z : Set ℂ} : In Z (0 : Op X) := by
  intro z hz hn
  obtain ⟨_,he⟩ := spectrum_sum (0 : Op X) (fun _ : Unit => 0) (fun _ => 0)
    (by simp) (fun _ => by simp) hz hn
  exact (hn he.symm).elim

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {E : ∀ i, J i → Op (B i)} (L : ∀ i, Grid (E i))
  {f : Config B → ℂ} {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)} {R : ∀ i, Placement α D (B i)}
  {K : ∀ i, Op (B i)} {A : Audience α D} {Z : Set ℂ} {n : ℕ}


omit [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Fintype (J i)] in
theorem multi (a : Config J) (t : I) (i : (L t).I) (s : Finset (Positions L))
    (hj : (⟨t,i⟩ : Positions L) ∉ s) (hx : Fintype.card (Config B) ≤ n) :
    multiplicity L t i s a ∈ Set.image2 (· * ·) (ranks n) (ranks n) := by
  have hw : Fintype.card (Config (Row L a)) ≤ n := (width (grid L) a).trans hx
  have hu : Fintype.card (Config (Grouped L a)) ≤ n := (Fintype.card_congr (group L a)).symm.le.trans hw
  apply Set.mem_image2_of_mem
  · have h₀ := (Fintype.card_le_of_surjective _
      ((Change.Bundle.view (Row L a) s).add ⟨t,i⟩ hj).onto).trans hw
    exact Set.mem_image_of_mem (fun k : ℕ => (k : ℂ))
      (show Fintype.card (Row L a ⟨t,i⟩ × Slice (Row L a) s) ∈ Set.Iic n from h₀)
  exact Set.mem_image_of_mem _ ((Fintype.card_le_of_surjective _
    (Change.Bundle.view (Grouped L a) {t}ᶜ).onto).trans hu)

omit [∀ i, DecidableEq (J i)] in
theorem table_in (h : ∀ t, Sectors (E t)) (a : Config J)
    (t : I) (i : (L t).I) (s : Finset (Positions L)) (hj : (⟨t,i⟩ : Positions L) ∉ s)
    (hx : Fintype.card (Config B) ≤ n) (ht : Fintype.card (B t) ≤ n)
    (hp : localKet L f a ≠ 0 →
      In Z (reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩)))
    (hv : localKet L f a ≠ 0 →
      In (jointList n Z) (reduced (localKet L f a) (Change.Bundle.view (Row L a) s))) :
    In (cutList n Z) (left (table L f t i s a)) ∧
      In (cutList n Z) (right (table L f t i s a)) := by
  let W := shown L f t i s h hj a
  by_cases ha : localKet L f a = 0
  · rw [W.zero (by rw [ha,zero_reduced])]
    have hz : left (0 : Op (B t × Config B)) = 0 := by ext; simp [left]
    have hz' : right (0 : Op (B t × Config B)) = 0 := by ext; simp [right]
    rw [hz,hz']
    exact ⟨zero_in,zero_in⟩
  have hw : Fintype.card (Config (Row L a)) ≤ n := (width (grid L) a).trans hx
  have hm := multi L a t i s hj hx
  apply both_in W (chart_iso ((L t).iso _) i) (reduced_psd _ _)
  · rw [Change.first]
    exact (hp ha).mono Set.subset_union_left
  · have hh : right (reduced (localKet L f a) ((Change.Bundle.view (Row L a) s).add ⟨t,i⟩ hj)) =
        reduced (localKet L f a) (Change.Bundle.view (Row L a) s) := reduced_right _ _ _ _ _
    erw [hh]
    exact (hv ha).mono Set.subset_union_right
  · exact Set.mem_image2_of_mem hm (Set.mem_image_of_mem _
      ((Fintype.card_le_of_surjective _ (Change.Bundle.view (Row L a) sᶜ).onto).trans hw))
  exact Set.mem_image2_of_mem hm (Set.mem_image_of_mem _
    ((Fintype.card_le_of_surjective _ (Change.Bundle.view ((L t).T (a t)) {i}ᶜ).onto).trans
     ((width (L t) (a t)).trans ht)))

end Mass

end Holant.Pauli

