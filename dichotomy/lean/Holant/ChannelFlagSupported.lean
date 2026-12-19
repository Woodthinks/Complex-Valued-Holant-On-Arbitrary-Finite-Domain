import Holant.ChannelFlagSector
import Holant.ClassicalComplete

/-!
# The same separation on the support of a singular return

The inverse square root is the supported power at minus one half.
Every cancellation occurs within the sum of the physical sectors.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive.Supported

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

theorem comparisons (H : Pauli.Physical S) (hd : D.PosSemidef) (hg : P.Allows S D)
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
        simp only [root_sq hd,Matrix.mul_assoc]
  simp only [e]
  exact compare_test H hr hr

variable (H : Pauli.Physical S) (hd : D.PosSemidef) (hg : P.Allows S D)
    (h : Sectors E) (he : (P.pair P).Allows S (Register.control E E))

variable (hs : SupportOf D (∑ j, E j))

include H hd hg h he hs in
theorem separate (i j : J) (hn : i ≠ j) : E i * D * E j = 0 := by
  let T (i : J) := root D * E i * root D
  have hp (i : J) : (T i).PosSemidef := by
    have hr : (E i).PosSemidef := by
      simpa only [h.adj,h.idem] using posSemidef_self_mul_conjTranspose (E i)
    simpa only [root_star] using hr.mul_mul_conjTranspose_same (root D)
  let V := powerAt hd (-(1/2))
  have hl : V * root D = ∑ j, E j := by
    unfold V
    rw [← powerAt_root hd,powerAt_mul,neg_add_cancel,hs.eq_powerAt hd]
  have hr : root D * V = ∑ j, E j := by
    unfold V
    rw [← powerAt_root hd,powerAt_mul,add_neg_cancel,hs.eq_powerAt hd]
  have hu (a : J) : V * T a * V = E a := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hl,h.sum_fix,Matrix.mul_assoc,hr,h.fix_sum]
  have ha : trace (T i * T j) = 0 := by
    by_contra ha
    obtain ⟨c,hc,e⟩ := projective_gram h hp (comparisons H hd hg he) ha
    have h' : E j = c • E i := by
      rw [← hu j,e,Matrix.mul_smul,Matrix.smul_mul,hu]
    exact h.live j (by rw [← h.idem j,show E j * E j = 0 by
      conv_lhs => lhs; rw [h']
      rw [Matrix.smul_mul,h.orth _ _ hn,smul_zero]])
  have hk := disjoint_positive (hp i) (hp j) ha
  have u : V * (T i * T j) * V = 0 := by rw [hk,Matrix.mul_zero,Matrix.zero_mul]
  have heq : V * (T i * T j) * V =
      (V * root D) * E i * (root D * root D) * E j * (root D * V) := by
    simp only [T,Matrix.mul_assoc]
  rw [heq,hl,hr,h.sum_fix,root_sq hd,Matrix.mul_assoc _ (E j),h.fix_sum] at u
  exact u

include H hd hg h he hs in
theorem commutes (i : J) : Commute D (E i) := by
  have hc : Commute D (∑ j, E j) := by
    show D * (∑ j, E j) = (∑ j, E j) * D
    rw [hs.fixed]
    simpa only [Matrix.conjTranspose_mul,hs.hermitian,hd.isHermitian.eq] using
      congrArg Matrix.conjTranspose hs.fixed
  have q (j : J) (hji : j ≠ i) := separate H hd hg h he hs j i hji
  have r (j : J) (hji : j ≠ i) := separate H hd hg h he hs i j hji.symm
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

end Positive.Supported
end Holant.Channel.Filtration