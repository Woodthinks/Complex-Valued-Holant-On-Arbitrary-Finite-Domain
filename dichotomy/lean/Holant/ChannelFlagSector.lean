import Holant.ClassicalGridSpectra

/-!
# Positive returns on the classical sectors

The available test compares Eᵢ D with Eⱼ D. By cyclicity of trace
this is the positive Gram test for D^{1/2} Eᵢ D^{1/2}. Distinct
sectors are linearly independent, so the off-diagonal terms vanish.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

theorem comparisons (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    (he : (P.pair P).Allows S (Register.control E E)) :
    Reader.Pass (Reader.controlled E E (fun i j =>
      trace ((root D * E i * root D) * (root D * E j * root D)))) := by
  have h : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have hr : (P.pair P).Allows S (Register.control E (fun i => E i * D)) := by
    have u := he.mul (h.pair hg)
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one] at u
    exact u
  have e (i j : J) : trace ((root D * E i * root D) * (root D * E j * root D)) =
      trace (E i * D * (E j * D)) := by
    calc
      _ = trace (root D * (E i * (root D * root D) * E j * root D)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [trace_mul_comm (root D),Matrix.mul_assoc _ (root D) (root D)]
        simp only [root_sq hd.posSemidef,Matrix.mul_assoc]
  simp only [e]
  exact compare_test H hr hr

variable (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    (h : Sectors E) (he : (P.pair P).Allows S (Register.control E E))

include H hd hg h he in
theorem separate (i j : J) (hn : i ≠ j) : E i * D * E j = 0 := by
  let T (i : J) := root D * E i * root D
  have hp (i : J) : (T i).PosSemidef := by
    have hr : (E i).PosSemidef := by
      simpa only [h.adj,h.idem] using posSemidef_self_mul_conjTranspose (E i)
    simpa only [root_star] using hr.mul_mul_conjTranspose_same (root D)
  have hu := (root_pd hd).isUnit
  have ha : trace (T i * T j) = 0 := by
    by_contra ha
    obtain ⟨c,hc,e⟩ := projective_gram h hp (comparisons H hd hg he) ha
    unfold T at e
    rw [← Matrix.smul_mul,← Matrix.mul_smul] at e
    have h' : E j = c • E i := hu.mul_right_inj.mp (hu.mul_left_inj.mp e)
    exact h.live j (by rw [← h.idem j,show E j * E j = 0 by
      conv_lhs => lhs; rw [h']
      rw [Matrix.smul_mul,h.orth _ _ hn,smul_zero]])
  have hk := disjoint_positive (hp i) (hp j) ha
  unfold T at hk
  apply hu.mul_right_inj.mp
  apply hu.mul_left_inj.mp
  rw [mul_zero,zero_mul]
  have u : root D * (E i * (root D * root D) * E j) * root D = 0 := by
    simpa only [Matrix.mul_assoc] using hk
  rw [root_sq hd.posSemidef] at u
  exact u

include H hd hg h he in
theorem commutes (hc : Commute D (∑ j, E j)) (i : J) : Commute D (E i) := by
  have q (j : J) (hji : j ≠ i) := separate H hd hg h he j i hji
  have r (j : J) (hji : j ≠ i) := separate H hd hg h he i j hji.symm
  have h₁ : D * E i = E i * D * E i := by
    calc
      _ = D * (∑ j, E j) * E i := by
        rw [Matrix.mul_assoc,Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ i),h.idem]
        exact fun j _ hj => h.orth _ _ hj
      _ = _ := by
        rw [hc.eq,Matrix.sum_mul,Matrix.sum_mul,sum_eq_single_of_mem i (mem_univ i)]
        exact fun j _ hj => q j hj
  have h₂ : E i * D = E i * D * E i := by
    calc
      _ = E i * ((∑ j, E j) * D) := by
        rw [← Matrix.mul_assoc,Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i),h.idem]
        exact fun j _ hj => h.orth _ _ (Ne.symm hj)
      _ = _ := by
        rw [← hc.eq,← Matrix.mul_assoc,Matrix.mul_sum,sum_eq_single_of_mem i (mem_univ i)]
        exact fun j _ hj => r j hj
  exact h₁.trans h₂.symm

end Positive
end Holant.Channel.Filtration