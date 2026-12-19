import Holant.ClassicalDistinct

/-!
# Completeness of a local refinement

A complete list of branch marginals has the following intrinsic
characterization. A projection fixing every branch has to fix the
original supported block. This avoids rank decisions inside the proof.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {X I : Type} [Fintype I] [Fintype X]
  {P : Op X} {E : I → Op X}

theorem Sectors.sum_star (h : Sectors E) : (∑ i, E i)ᴴ = ∑ i, E i := by
  simp only [Matrix.conjTranspose_sum,h.adj]

theorem Sectors.sum_fix (h : Sectors E) (i : I) : (∑ j, E j) * E i = E i := by
  rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h.idem]
  exact fun j _ hj => h.orth _ _ hj

theorem Sectors.fix_sum (h : Sectors E) (i : I) : E i * (∑ j, E j) = E i := by
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h.idem]
  exact fun j _ hj => h.orth _ _ hj.symm

theorem Sectors.sum_idem (h : Sectors E) : (∑ i, E i) * (∑ i, E i) = ∑ i, E i := by
  simp only [Matrix.mul_sum,h.sum_fix]

variable [DecidableEq X]

def supports {I : Type} {M : I → Op X} (hp : ∀ i, (M i).PosSemidef) (i : I) :=
  powerAt (hp i) 0

variable {M : I → Op X}

omit [Fintype I] in
theorem support_fixed {R : Op X} (hr : R.PosSemidef) (hs : P * R = R) :
    P * powerAt hr 0 = powerAt hr 0 := by
  have he : powerAt hr 0 = R * powerAt hr (-1) := by
    calc
      _ = powerAt hr 1 * powerAt hr (-1) := by rw [powerAt_mul,add_neg_cancel]
      _ = _ := by rw [powerAt_one]
  rw [he,← Matrix.mul_assoc,hs]

theorem sum_fixes_branches (hp : ∀ i, (M i).PosSemidef)
    (h : Sectors (named (supports hp))) (i : I) :
    (∑ p, named (supports hp) p) * M i = M i := by
  have he := (powerAt_support (hp i)).fixed
  change supports hp i * M i = M i at he
  by_cases hz : supports hp i = 0
  · rw [hz,Matrix.zero_mul] at he
    rw [← he,Matrix.mul_zero]
  let p : Name (supports hp) := ⟨Set.rangeFactorization _ i,hz⟩
  have hs : (∑ q, named (supports hp) q) * supports hp i = supports hp i := h.sum_fix p
  calc
    _ = (∑ p, named (supports hp) p) * (supports hp i * M i) := by rw [he]
    _ = _ := by rw [← Matrix.mul_assoc,hs,he]

structure Covers (P : Op X) (M : I → Op X) : Prop where
  herm : Pᴴ = P
  within : ∀ i, P * M i = M i
  span : ∀ Q : Op X, (∀ i, Q * M i = M i) → Q * P = P

theorem Covers.sum {R : Op X} (hr : R.PosSemidef) (h : SupportOf R P) (hR : R = ∑ i, M i)
    (hm : ∀ i, P * M i = M i) : Covers P M where
  herm := h.hermitian
  within := hm
  span Q hq := by
    have he : Q * R = R := by rw [hR]; simp only [Matrix.mul_sum,hq]
    rw [h.eq_powerAt hr]
    exact support_fixed hr he

omit [Fintype I] in
theorem Covers.subordinate (h : Covers P M) (hp : ∀ i, (M i).PosSemidef)
    (p : Name (supports hp)) : P * named (supports hp) p = named (supports hp) p := by
  obtain ⟨i,hi⟩ := named_exists p
  rw [← hi]
  exact support_fixed (hp i) (h.within i)

theorem Covers.total (h : Covers P M) (hp : ∀ i, (M i).PosSemidef)
    (k : Sectors (named (supports hp))) : ∑ p, named (supports hp) p = P := by
  have hn := h.span _ (sum_fixes_branches hp k)
  have he := congrArg Matrix.conjTranspose hn
  rw [Matrix.conjTranspose_mul,h.herm,k.sum_star,Matrix.mul_sum] at he
  simpa only [h.subordinate hp] using he

end Conditional

end Holant.Pauli

