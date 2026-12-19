import Mathlib.LinearAlgebra.Matrix.Kronecker
import Holant.MachineFrobenius

/-!
# Recovering projections from a copy tensor

A resolution of an arbitrary support by nonzero pairwise orthogonal idempotents
is determined up to permutation by the tensor which places the same
projector on both outputs. The argument uses neither a chosen trace
normalization nor an involution, so blocks of arbitrary ranks are allowed.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

open scoped Kronecker
variable {I J X k : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] [Field k]

structure Cut (P : I → Matrix X X k) : Prop where
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  live : ∀ i, P i ≠ 0

namespace Cut

def copy (P : I → Matrix X X k) := ∑ i, P i ⊗ₖ P i

variable {P : I → Matrix X X k} {Q : J → Matrix X X k}

theorem first (h : Cut P) (i : I) :
    (P i ⊗ₖ (1 : Matrix X X k)) * copy P = P i ⊗ₖ P i := by
  rw [copy,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,h.idem,Matrix.one_mul]
  · intro j _ hij
    rw [← Matrix.mul_kronecker_mul,h.orth _ _ (Ne.symm hij),Matrix.zero_kronecker]

theorem last (h : Cut P) (i : I) :
    copy P * (P i ⊗ₖ (1 : Matrix X X k)) = P i ⊗ₖ P i := by
  rw [copy,Matrix.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,h.idem,Matrix.mul_one]
  · intro j _ hji
    rw [← Matrix.mul_kronecker_mul,h.orth _ _ hji,Matrix.zero_kronecker]

omit [Fintype I] [DecidableEq X] in
theorem injective (h : Cut P) : Function.Injective P := by
  intro i j he
  by_contra a
  have t := h.orth _ _ a
  rw [he,h.idem] at t
  exact h.live _ t

theorem match_one (h : Cut P) (g : Cut Q) (e : copy P = copy Q) (i : I) :
    ∃ j, P i = Q j := by
  classical
  have n : ∃ j, P i * Q j ≠ 0 := by
    by_contra! z
    have r : P i ⊗ₖ P i = 0 := by
      rw [← h.first,e,copy,Matrix.mul_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [← Matrix.mul_kronecker_mul,z j,Matrix.zero_kronecker]
    apply h.live i
    ext a b
    exact eq_zero_of_mul_self_eq_zero (congrArg
      (fun M : Matrix (X × X) (X × X) k => M (a,a) (b,b)) r)
  obtain ⟨j,nz⟩ := n
  have t : (P i * Q j) ⊗ₖ P i = (P i * Q j) ⊗ₖ Q j := by
    have w := Matrix.mul_assoc (P i ⊗ₖ (1 : Matrix X X k)) (copy P)
      (Q j ⊗ₖ (1 : Matrix X X k))
    rwa [h.first,e,g.last,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul] at w
  have s : ∃ a b, (P i * Q j) a b ≠ 0 := by
    by_contra! u
    exact nz (Matrix.ext u)
  obtain ⟨a,b,hab⟩ := s
  exact ⟨j, Matrix.ext fun x y => mul_left_cancel₀ hab
    (congrArg (fun M : Matrix (X × X) (X × X) k => M (a,x) (b,y)) t)⟩

theorem unique (h : Cut P) (g : Cut Q) (e : copy P = copy Q) :
    ∃ r : I ≃ J, ∀ i, P i = Q (r i) := by
  choose a ha using h.match_one g e
  have b : Function.Bijective a := by
    constructor
    · exact fun i j hij => h.injective ((ha i).trans ((congrArg Q hij).trans (ha j).symm))
    · intro j
      obtain ⟨i,hi⟩ := g.match_one h e.symm j
      exact ⟨i,g.injective ((ha i).symm.trans hi.symm)⟩
  exact ⟨Equiv.ofBijective a b,ha⟩

end Cut
end Holant.Oracle.Chart
