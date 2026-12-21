import Framework.BinaryLaw
import Framework.Unmarked

/-! Only a pin can cut down the two assignments of a path. When the growth parameter is off, the supported path weights coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

theorem paired_dot (x y : Fin 4 → K) (a : pairs x ≠ 0) (b : pairs y ≠ 0) :
    x ⬝ᵥ (x+y)=0 := by
  simp [pairs] at a b
  simp only [dotProduct,Pi.add_apply,Fin.sum_univ_four,a.1,a.2,b.1,b.2]
  rw [CharTwo.add_self_eq_zero,zero_add,CharTwo.add_self_eq_zero]

theorem paired_affine : Affine pairs := by
  intro x y a b z
  simp [pairs] at a b
  simp [pairs,a.1,a.2,b.1,b.2]

theorem light_x {c : Kind} (r : Row) (i : Tag) (n : ¬special c i) :
    Coherent (X r c i) ∧ (growth r=false → Affine (X r c i)) ∧
    (pinned r=false → ∀ a, X r c i (fun _ => a) ≠ 0) := by
  have m : Coherent equal2 ∧ (growth r=false → Affine equal2) ∧
      (pinned r=false → ∀ a, equal2 (fun _ => a) ≠ 0) := by
    refine ⟨?_,?_,by simp [equal2]⟩
    · intro x y a b
      simp [equal2] at a b
      simp only [dotProduct,Fin.sum_univ_two,Pi.add_apply,a,b,CharTwo.add_self_eq_zero]
    · intro _ x y a b
      simp [equal2] at a b
      simp [equal2,a,b]
  have p : Coherent pairs ∧ (growth r=false → Affine pairs) ∧
      (pinned r=false → ∀ a, pairs (fun _ => a) ≠ 0) :=
    ⟨paired_dot,fun _ => paired_affine,by simp [pairs]⟩
  rcases i with _|i
  · exact m
  fin_cases i
  · change Coherent (first r) ∧ (growth r=false → Affine (first r)) ∧
      (pinned r=false → ∀ a, first r (fun _ => a) ≠ 0)
    refine ⟨?_,fun k => ?_,?_⟩
    · intro x y a b
      exact m.1 _ _ (fun l => a (ite_eq_right (by simpa [equal2] using l)))
        (fun l => b (ite_eq_right (by simpa [equal2] using l)))
    · rw [show first r=equal2 by funext t;simp [first,k,equal2]]
      exact m.2.1 k
    · intro _ a
      by_cases h : growth r && decide (a=0) <;> simp only [first,ite_true,h,ite_false,Bool.false_eq_true] <;> decide
  · by_cases t : pinned r=true
    · change Coherent (pin r) ∧ (growth r=false → Affine (pin r)) ∧ _
      have e (x y) (a : pin r x ≠ 0) (b : pin r y ≠ 0) : x+y=0 := by
        simp [pin,t] at a b
        funext i
        fin_cases i <;> simp [a.1,b.1,a.2,b.2,CharTwo.add_self_eq_zero]
      refine ⟨?_,?_,fun l => (Bool.false_ne_true (l.symm.trans t)).elim⟩
      · intro x y a b
        rw [e x y a b,dotProduct_zero]
      · intro _ x y a b z
        rw [e x y a b,add_zero]
    · have q : pin r=equal2 := by funext z;simp [pin,t,equal2]
      change Coherent (pin r) ∧ (growth r=false → Affine (pin r)) ∧
        (pinned r=false → ∀ a, pin r (fun _ => a) ≠ 0)
      rwa [q]
  · exact p
  cases c
  · exact p
  · exact (n ⟨rfl,rfl⟩).elim
  · exact (n ⟨rfl,rfl⟩).elim
  · exact (n ⟨rfl,rfl⟩).elim
  · exact p

end Holant.Framework.Examples
