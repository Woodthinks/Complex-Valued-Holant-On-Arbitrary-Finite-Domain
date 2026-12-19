import Holant.ClassicalMassAxis

/-!
# Joint spectra from matched one-position cuts

Each step adjoins one position by the matched channel formula. Scaling
to unit trace is performed just once for the whole local ket.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Change Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {g : Config D → ℂ} {Z : Set ℂ} {n : ℕ}

theorem reindex {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {M : Op X} (h : In Z M) (hm : M.PosSemidef) (e : Y ≃ X) :
    In Z (M.submatrix e e) := by
  let U := (1 : Op X).submatrix e id
  have hu : Uᴴ * U = 1 := by
    unfold U
    rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,Matrix.submatrix_mul_equiv,
      Matrix.one_mul,Matrix.submatrix_id_id]
  have hh : expand U M = M.submatrix e e := by
    unfold U expand
    rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
      ← Matrix.submatrix_id_id M,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul,Matrix.mul_one,Matrix.submatrix_id_id]
  exact hh ▸ (embedding hu hm).mpr h

def stages (n : ℕ) (Z : Set ℂ) : ℕ → Set ℂ
  | 0 => insert 1 Z
  | k+1 => grow n (stages n Z k)

theorem stages_finite (hz : Z.Finite) (n k : ℕ) : (stages n Z k).Finite := by
  induction k with
  | zero => exact hz.insert 1
  | succ k ih => exact grow_finite ih n

theorem stages_mono (n : ℕ) (Z : Set ℂ) : Monotone (stages n Z) :=
  monotone_nat_of_le_succ fun _ => subset_grow _ _

theorem one_stage (n : ℕ) (Z : Set ℂ) (k : ℕ) : Z ⊆ stages n Z k :=
  (Set.subset_insert _ _).trans (stages_mono n Z (Nat.zero_le k))

omit [∀ i, DecidableEq (D i)] in
theorem empty_in {X : Type} [Fintype X] [DecidableEq X] (A : Bundle D ∅ X) (hg : NormOne g) :
    In (insert 1 Z) (reduced g A) := by
  have hs : Subsingleton X := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := A.onto x
    obtain ⟨b,rfl⟩ := A.onto y
    rw [A.eq]
    simp
  have he : reduced g A = 1 := by
    ext x y
    obtain rfl : x = y := hs.elim _ _
    have ht := reduced_trace g A hg
    rw [trace,MatchedSpace.single_sum hs x,Matrix.diag_apply] at ht
    rw [ht,Matrix.one_apply,ite_eq_left rfl]
  rw [he]
  intro z hz hn
  obtain ⟨_,h⟩ := spectrum_sum 1 (fun _ : Unit => 1) (fun _ => 1) (by simp)
    (fun _ => by simp) hz hn
  exact Or.inl h.symm

theorem stages_in (hg : NormOne g) (h : ∀ i, In Z (reduced g (Bundle.one D i)))
    (hx : Fintype.card (Config D) ≤ n)
    (hc : ∀ i s (hi : i ∉ s), Matched (reduced g ((Bundle.view D s).add i hi)))
    (s : Finset I) :
    In (stages n Z s.card) (reduced g (Bundle.view D s)) := by
  induction s using Finset.induction with
  | empty => rw [Finset.card_empty]; exact empty_in _ hg
  | @insert j s hj ih =>
    let A := Bundle.view D s
    let B := A.add j hj
    have hx' : Fintype.card (D j) ≤ n :=
      (Fintype.card_le_of_surjective _ (Bundle.one D j).onto).trans hx
    have hy : Fintype.card (Slice D s) ≤ n :=
      (Fintype.card_le_of_surjective _ A.onto).trans hx
    have hl : left (reduced g B) = reduced g (Bundle.one D j) := reduced_left g _ _ _ _
    have hr : right (reduced g B) = reduced g A := reduced_right g _ _ _ _
    have hs : In (grow n (stages n Z s.card)) (reduced g B) := by
      obtain ⟨M,hM⟩ := hc j s hj
      change M.rho = reduced g B at hM
      rw [← hM]
      refine (merge (M := M) hx' hy ?_ ?_).1
      · rw [hM,hl]
        exact (h j).mono (one_stage _ _ _)
      rw [hM,hr]
      exact ih
    rw [Finset.card_insert_of_notMem hj,reduced_submatrix g (Bundle.view D (insert j s)) B]
    exact reindex hs (reduced_psd _ _) _

end Mass

end Holant.Pauli

