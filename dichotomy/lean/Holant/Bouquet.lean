import Holant.Criterion
import Holant.Structure

/-! The two different ordered splits in the bouquet example in Section 7. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Marginal

def table (a b : Bool) : ℂ := if a && b then 2 else 1

def T (p : Port → Bool) : ℂ :=
  if p (false,false) = p (true,false) ∧ p (false,true) = p (true,true)
  then table (p (false,false)) (p (false,true)) else 0

theorem diagonal (y z v w : Bool) (h : y ≠ v ∨ z ≠ w) :
    joint (reverseSplit T) y z v w = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp only [reverseSplit, T, Cover.args]
  by_cases hx : y = i.1 ∧ z = i.2
  · have hn : ¬(v = i.1 ∧ w = i.2) :=
      fun hy => h.elim (fun e => e (hx.1.trans hy.1.symm))
        (fun e => e (hx.2.trans hy.2.symm))
    simp [hn]
  · simp [hx]

theorem reverse_passes : Pass (reverseSplit T) :=
  pass_of_diagonal _ diagonal

set_option maxRecDepth 4000 in
theorem lhs_entry : lhs (split T) false (false,false) true (false,true) = 2 := by
  norm_num [lhs, first, second, joint, split, T, table, Cover.args, Fintype.sum_bool,
    Fintype.sum_prod_type]

set_option maxRecDepth 4000 in
theorem rhs_entry : rhs (split T) false (false,false) true (false,true) = 5 := by
  have h : (starRingEnd ℂ) 2 = 2 := by rw [map_ofNat]
  norm_num [h, rhs, first, second, joint, split, T, table, Cover.args, Fintype.sum_bool,
    Fintype.sum_prod_type]

theorem forward_fails : ¬Pass (split T) := by
  intro h
  have k := h false (false,false) true (false,true)
  rw [lhs_entry, rhs_entry] at k
  norm_num at k

open Holant.Directed

theorem balanced : Balanced T := by
  apply reflected_balanced
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [T, table, Cover.args]

theorem nonzero : T ≠ 0 := by
  intro h
  have e := congrFun h (Cover.args false false false false)
  simp [T, table, Cover.args] at e

theorem fails_base : ¬PassesBase T := base_failure balanced nonzero forward_fails

def language : Alphabet Bool where
  count := 1
  arity _ := 4
  entry _ x := T (x ∘ order.symm)
  algebraic := by
    intro i x
    have twoAlg : IsAlgebraic ℚ (2 : ℂ) := by
      simpa using (isAlgebraic_natCast (R := ℚ) (A := ℂ) 2)
    unfold T table
    split_ifs
    · exact twoAlg
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

theorem realized : ∃ G : Gadget language, G.eval = T := by
  obtain ⟨G,h⟩ := Structure.single_boundary language ⟨0,by exact Nat.zero_lt_succ 0⟩ order
  refine ⟨G, ?_⟩
  funext p
  rw [h]
  change T ((p ∘ order) ∘ order.symm) = T p
  apply congrArg T
  funext a
  simp

theorem language_fails : ¬Passes language := by
  obtain ⟨G,hG⟩ := realized
  intro h
  apply fails_base
  rw [← hG]
  exact h G

theorem no_odd_boundary {n : ℕ} (G : Diagram language (Fin n)) : Even n := by
  have e : ∀ k : language.Label, Even (language.degree k) := by
    rintro (_|i)
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  simpa using G.graph.even_boundary (fun v => e (G.graph.label v))

end Holant.Bouquet
