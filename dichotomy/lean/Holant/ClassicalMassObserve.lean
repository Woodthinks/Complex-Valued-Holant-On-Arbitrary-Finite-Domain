import Holant.ClassicalMass

/-!
# Reading partial labels with the full register

One copy of the label tuple controls an arbitrary subset of its
projections. Ignoring a label repeats the corresponding history by
the size of that label set.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

def part (E : ∀ i, J i → Op (B i)) (s : Finset I) (i : I) (b : J i) : Op (B i) :=
  if i ∈ s then E i b else 1

abbrev see (E : ∀ i, J i → Op (B i)) (s : Finset I) := family (part E s)

def copies (J : I → Type) [∀ i, Fintype (J i)] (s : Finset I) :=
  ∏ i, if i ∈ s then 1 else Fintype.card (J i)

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem copies_le (J : I → Type) [∀ i, Fintype (J i)] (s : Finset I) (a : Config J) :
    copies J s ≤ Fintype.card (Config J) := by
  change copies J s ≤ Fintype.card (∀ i, J i)
  rw [copies,Fintype.card_pi]
  apply Finset.prod_le_prod
  intro i _
  split
  · exact Fintype.card_pos_iff.mpr ⟨a i⟩
  exact le_rfl

omit [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)] in
theorem adj (h : ∀ i, Sectors (E i)) (s : Finset I) (a : Config J) :
    (see E s a)ᴴ = see E s a := by
  rw [see,family,kron_star]
  apply congrArg kron
  funext i
  rw [part]
  split
  · exact (h i).adj _
  exact Matrix.conjTranspose_one

omit [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)] in
theorem idem (h : ∀ i, Sectors (E i)) (s : Finset I) (a : Config J) :
    see E s a * see E s a = see E s a := by
  rw [see,family,kron_mul]
  apply congrArg kron
  funext i
  rw [part]
  split
  · exact (h i).idem _
  exact Matrix.one_mul _

omit [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)] in
theorem ordered (s : Finset I) {i : I} (hi : i ∉ s) (a b : Config J) :
    Commute (see E s a) (see E {i} b) := by
  change _ * _ = _ * _
  simp only [see,family,kron_mul]
  apply congrArg kron
  funext u
  by_cases e : u = i
  · subst u
    simp [part,hi]
  simp [part,e]

omit [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)] in
theorem extend (s : Finset I) {i : I} (hi : i ∉ s) (a : Config J) :
    see E (insert i s) a = see E s a * see E {i} a := by
  rw [(ordered s hi a a).eq]
  exact adjoin (fun u => E u (a u)) hi

theorem sum_see (h : ∀ i, (∑ j, E i j) * reduced f (Change.Bundle.one B i) =
    reduced f (Change.Bundle.one B i)) (s : Finset I) :
    (∑ a, see E s a) *ᵥ f = (copies J s : ℂ) • f := by
  let G := fun i => if i ∈ s then ∑ b, E i b else (1 : Op (B i))
  let c := fun i => if i ∈ s then 1 else Fintype.card (J i)
  have hh (i : I) : (∑ j, part E s i j) = (c i : ℂ) • G i := by
    by_cases hi : i ∈ s
    · simp [part,hi,c,G]
    simp only [part,ite_eq_right hi,c,G,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul ℂ]
  have hg (i : I) : G i * reduced f (Change.Bundle.one B i) =
      reduced f (Change.Bundle.one B i) := by
    by_cases hi : i ∈ s <;> simp [G,hi,h]
  have he : (∑ a, see E s a) = (copies J s : ℂ) • kron G := by
    rw [see,family_sum]
    ext x y
    simp only [kron,Matrix.of_apply,hh,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
    change (∏ i, (c i : ℂ)) * _ = ((∏ i, c i : ℕ) : ℂ) * _
    rw [Nat.cast_prod]
  rw [he,Matrix.smul_mulVec,fixed _ _ hg]

end Mass

end Holant.Pauli

