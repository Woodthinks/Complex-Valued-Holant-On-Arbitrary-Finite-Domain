import Holant.ClassicalMarginal
import Mathlib.Tactic.Abel

/-!
# Telescoping shared logarithms

For a fixed position add the others in any order. The increment of
the conditional defect at each addition is symmetric in two positions.
This needs only the subsets along one chain for that position.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Shared
open Finset
variable {E I : Type} [AddCommGroup E] [Module ℝ E] [Fintype I] [DecidableEq I]
    (H : I → Submodule ℝ E) (U : Finset I → E)

def defect (i : I) (s : Finset I) := U {i} + U s - U (insert i s)

def shared (i : I) := ⨆ j, ⨆ (_ : j ≠ i), H i ⊓ H j

omit [Fintype I] [Module ℝ E] in
theorem increment (i j : I) (s : Finset I) :
    defect U i (insert j s) - defect U i s =
      defect U j (insert i s) - defect U j s := by
  simp only [defect,Finset.insert_comm j i]
  abel

omit [Fintype I] in
theorem telescoping (h : ∀ i s, i ∉ s → defect U i s ∈ H i)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    defect U i s - U ∅ ∈ shared H i := by
  induction s using Finset.induction_on with
  | empty => simp [defect,add_sub_cancel_left]
  | @insert j s hj ih =>
    obtain ⟨hne,hs⟩ := (show i ≠ j ∧ i ∉ s by simpa only [mem_insert,not_or] using hi)
    rw [← sub_add_sub_cancel _ (defect U i s) _]
    apply (shared H i).add_mem _ (ih hs)
    apply Submodule.mem_iSup_of_mem j
    apply Submodule.mem_iSup_of_mem hne.symm
    refine ⟨(H i).sub_mem (h i _ hi) (h i _ hs),?_⟩
    rw [increment]
    exact (H j).sub_mem (h j _ (by simpa only [mem_insert,not_or] using And.intro hne.symm hj)) (h j s hj)

theorem split (h : ∀ i s, i ∉ s → defect U i s ∈ H i)
    (he : U ∅ = 0) (hc : ∀ s, U s = U sᶜ) (i : I) :
    U {i} ∈ shared H i := by
  have hh := telescoping H U h i {i}ᶜ (by simp)
  have ei : insert i ({i}ᶜ : Finset I) = univ := by
    ext j
    by_cases e : j = i <;> simp [e]
  have hf : U univ = 0 := by rw [hc univ,compl_univ,he]
  rw [defect,ei,hf,← hc {i},he,sub_zero,sub_zero,← two_smul ℝ] at hh
  have h' := (shared H i).smul_mem (2 : ℝ)⁻¹ hh
  rwa [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at h'

end Holant.Shared
