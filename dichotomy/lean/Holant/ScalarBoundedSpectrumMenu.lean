import Holant.ScalarBookNormMenu
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! A finite entry palette and a dimension bound give a finite menu
containing every possible matrix spectrum. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Matrix
open scoped Classical

/-- All Gram entries of bounded matrices over a finite palette. -/
def boundedGramEntryMenu (S : Finset ℂ) (bound : ℕ) : Finset ℂ :=
  (Finset.range (bound + 1)).biUnion fun n =>
    (Finset.univ : Finset (Fin n → {z : ℂ // z ∈ S} × {z : ℂ // z ∈ S})).image
      (fun a => ∑ i,(a i).1.val * star (a i).2.val)

theorem gram_entry_mem_boundedMenu {A B : Type} [Fintype A] [Fintype B]
    (S : Finset ℂ) (bound : ℕ) (M : Matrix A B ℂ)
    (size : Fintype.card B ≤ bound) (entries : ∀ i j,M i j ∈ S) (i j : A) :
    (M * Mᴴ) i j ∈ boundedGramEntryMenu S bound := by
  let e := Fintype.equivFin B
  let row : Fin (Fintype.card B) → {z : ℂ // z ∈ S} × {z : ℂ // z ∈ S} :=
    fun k => (⟨M i (e.symm k),entries _ _⟩,⟨M j (e.symm k),entries _ _⟩)
  apply Finset.mem_biUnion.mpr
  refine ⟨Fintype.card B,Finset.mem_range.mpr (Nat.lt_succ_of_le size),?_⟩
  apply Finset.mem_image.mpr
  refine ⟨row,Finset.mem_univ _,?_⟩
  change (∑ k,M i (e.symm k) * star (M j (e.symm k))) = _
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using
    e.symm.sum_comp (fun k => M i k * star (M j k))

def boundedSpectrumMenu (S : Finset ℂ) (bound : ℕ) : Set ℂ :=
  ⋃ n ∈ Set.Iic bound,
    ⋃ A : Fin n → Fin n → {z : ℂ // z ∈ S},
      spectrum ℂ (Matrix.of fun i j => (A i j).val)

theorem boundedSpectrumMenu_finite (S : Finset ℂ) (bound : ℕ) :
    (boundedSpectrumMenu S bound).Finite := by
  unfold boundedSpectrumMenu
  exact (Set.finite_Iic bound).biUnion fun n _ =>
    Set.finite_iUnion fun A => Matrix.finite_spectrum (Matrix.of fun i j => (A i j).val)

theorem spectrum_mem_boundedSpectrumMenu {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset ℂ) (bound : ℕ) (M : Matrix A A ℂ)
    (size : Fintype.card A ≤ bound) (entries : ∀ i j,M i j ∈ S)
    {z : ℂ} (hz : z ∈ spectrum ℂ M) : z ∈ boundedSpectrumMenu S bound := by
  let e := Fintype.equivFin A
  let table : Fin (Fintype.card A) → Fin (Fintype.card A) → {z : ℂ // z ∈ S} :=
    fun i j => ⟨M (e.symm i) (e.symm j),entries _ _⟩
  have eq : (Matrix.of fun i j => (table i j).val) = Matrix.reindex e e M := rfl
  apply Set.mem_iUnion.mpr
  refine ⟨Fintype.card A,Set.mem_iUnion.mpr ⟨size,Set.mem_iUnion.mpr ⟨table,?_⟩⟩⟩
  rw [eq,Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_reindex]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz

def boundedGramSpectrumMenu (S : Finset ℂ) (bound : ℕ) : Set ℂ :=
  boundedSpectrumMenu (boundedGramEntryMenu S bound) bound

theorem boundedGramSpectrumMenu_finite (S : Finset ℂ) (bound : ℕ) :
    (boundedGramSpectrumMenu S bound).Finite :=
  boundedSpectrumMenu_finite _ _

theorem gram_spectrum_mem_boundedMenu {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (S : Finset ℂ) (bound : ℕ) (M : Matrix A B ℂ)
    (rows : Fintype.card A ≤ bound) (columns : Fintype.card B ≤ bound)
    (entries : ∀ i j,M i j ∈ S) {z : ℂ} (hz : z ∈ spectrum ℂ (M * Mᴴ)) :
    z ∈ boundedGramSpectrumMenu S bound :=
  spectrum_mem_boundedSpectrumMenu _ _ _ rows
    (gram_entry_mem_boundedMenu S bound M columns entries) hz

end Holant.Oracle.Modular.UniformNormalMenus
