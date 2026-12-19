import Holant.ClassicalMassTable
import Holant.ClassicalMassMarginal

/-!
# Finite spectra after an arbitrary register measurement

The bounds depend only on local dimensions and the nonzero
one-incidence spectra of the original ket. They hold simultaneously
for all choices of physically controlled, complete local panels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Filtration.Spectra

def base (n : ℕ) (L : Set ℂ) := sums n (insert 0 L)
def counted (n : ℕ) (L : Set ℂ) := Set.image2 (· * ·) (ranks n) L
def chain (n : ℕ) (L : Set ℂ) : ℕ → Set ℂ
  | 0 => base n L
  | k+1 => chain n L k ∪ cross n (counted n (chain n L k)) (counted n (base n L))

variable {L : Set ℂ} {n : ℕ}

theorem counted_finite (h : L.Finite) (n : ℕ) : (counted n L).Finite :=
  Set.Finite.image2 _ (ranks_finite _) h

theorem chain_finite (h : L.Finite) (n k : ℕ) : (chain n L k).Finite := by
  have hb : (base n L).Finite := sums_finite (h.insert _) _
  induction k with
  | zero => exact hb
  | succ k ih =>
    exact ih.union (cross_finite (counted_finite ih _) (counted_finite hb _) _)

theorem chain_mono (n : ℕ) (L : Set ℂ) : Monotone (chain n L) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

def singles (n : ℕ) (L : Set ℂ) := branchList n L (chain n L n)

theorem singles_finite (h : L.Finite) (n : ℕ) : (singles n L).Finite :=
  branch_finite h (chain_finite h _ _) _

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

omit [∀ i, DecidableEq (B i)] in
theorem mass_total (f : Config B → ℂ) (i : I) :
    trace (pure f) = trace (reduced f (Change.Bundle.one B i)) := by
  rw [reduced_one,left_trace]
  exact Fintype.sum_equiv (readOne B i) _ _ fun a => by
    simp only [Matrix.diag_apply,pure,Matrix.vecMulVec_apply,Pi.star_apply,Function.comp_apply,
      Equiv.symm_apply_apply]

omit [∀ i, Fintype (J i)] in
theorem mass_one (a : Config J) (i : I) :
    observation E f {i} a = trace (E i (a i) * reduced f (Change.Bundle.one B i)) := by
  let e := readOne B i
  have hp : (see E {i} a).submatrix e.symm e.symm =
      E i (a i) ⊗ₖ (1 : Op (Slice B (Other i))) := by
    ext ⟨x,y⟩ ⟨z,w⟩
    change kron (select (fun j => E j (a j)) {i}) (e.symm (x,y)) (e.symm (z,w)) = _
    have h1 := (Change.Bundle.one B i).read_split (Change.Bundle.view B (Other i)) rfl x y
    have h2 := (Change.Bundle.one B i).read_split (Change.Bundle.view B (Other i)) rfl z w
    change e.symm (x,y) i = x ∧ (Change.Bundle.view B (Other i)).read (e.symm (x,y)) = y at h1
    change e.symm (z,w) i = z ∧ (Change.Bundle.view B (Other i)).read (e.symm (z,w)) = w at h2
    rw [select_one,h1.1,h2.1,h1.2,h2.2,Matrix.kronecker_apply,Matrix.one_apply]
    simp
  rw [observation,reduced_one,partial_trace,← hp]
  have hf : vecMulVec (f ∘ (readOne B i).symm) (star (f ∘ (readOne B i).symm)) =
      (pure f).submatrix e.symm e.symm := rfl
  rw [hf,Matrix.submatrix_mul_equiv]
  exact (e.symm.sum_comp (fun x => (see E {i} a * pure f) x x)).symm

omit [∀ i, Fintype (J i)] in
theorem mass_all (h : ∀ i, Sectors (E i)) (a : Config J) (i : I) :
    observation E f Finset.univ a = trace (reduced (project E f a) (Change.Bundle.one B i)) := by
  have hall : part E Finset.univ = E := by funext u b; simp [part]
  have he : pure (project E f a) = family E a * pure f * family E a := by
    rw [pure,pure,project,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,
      (family_sectors h).adj]
  rw [observation,see,hall,← mass_total,he,Matrix.trace_mul_comm _ (family E a),
    ← Matrix.mul_assoc,(family_sectors h).idem]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  (H : Physical S) (h : ∀ i, Sectors (E i))
  (hc : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
  (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
  (hf : Available P S f)
  (hl : ∀ i, In L (reduced f (Change.Bundle.one B i)))
  (hx : ∀ i, Fintype.card (B i) ≤ n) (hj : Fintype.card (Config J) ≤ n)

include H h hc hs hf hl hx hj in
theorem all_masses (t : I) (s : Finset I) (a : Config J) :
    observation E f s a ∈ chain n L s.card := by
  have h₁ (i : I) (b : Config J) : observation E f {i} b ∈ base n L := by
    rw [mass_one]
    have hr := reduced_psd f (Change.Bundle.one B i)
    exact block_trace hr (hl i) (Filtration.Positive.Supported.commutes H hr
      ((single P i).marginal hf) (h i) (hc i) (hs i) _) ((h i).adj _) ((h i).idem _) (hx i)
  induction s using Finset.induction_on generalizing a with
  | empty =>
    have hz : see E ∅ a = 1 := by
      simp only [see,family,part,Finset.notMem_empty,↓reduceIte,kron_one]
    rw [observation,hz,Matrix.one_mul,mass_total f t,Finset.card_empty,chain]
    exact (hl t).trace_mem (reduced_psd _ _) (hx t)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,chain]
    apply Or.inr
    have he : observation E f (insert i s) a = pair E f s i a a := by
      rw [observation,extend s hi,pair,Matrix.mul_assoc]
    rw [he]
    refine bounded (family_sectors h) (family_sectors h) (pair_pos h s hi)
      (joint_test H h hc hf s i) hj ?_ ?_ _ _
    · intro b
      rw [row_value hs]
      exact Set.mem_image2_of_mem ⟨_,(copies_le J _ b).trans hj,rfl⟩ (ih b)
    intro b
    rw [col_value hs _ hi]
    exact Set.mem_image2_of_mem ⟨_,(copies_le J _ b).trans hj,rfl⟩ (h₁ _ b)

include H h hc hs hf hl hx hj in
theorem marginal_in (hk : Fintype.card I ≤ n) (a : Config J) (i : I) :
    In (singles n L) (reduced (project E f a) (Change.Bundle.one B i)) := by
  apply measured_in H h hc hs hf i (hl i) (hx i) a
  rw [← mass_all h]
  exact chain_mono n L (by simpa using hk) (all_masses H h hc hs hf hl hx hj i Finset.univ a)

end Mass

end Holant.Pauli

