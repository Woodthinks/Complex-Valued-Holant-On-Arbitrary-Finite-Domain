import Holant.MachineScanImages
import Holant.MachineCut

/-! Covariance of a complete support test. Each primal branch may
have a different change of basis on the other positions, provided
the column transformation is right invertible. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
variable {A B C J I K : Type} [Field K] [Fintype A] [Fintype B]
  {F : Matrix A B K} {P U V : Matrix A A K}
  {M : J → Matrix A B K} {Q : J → Matrix A A K}

theorem Range.change [Fintype C] [DecidableEq A] [DecidableEq B] (h : Range F P)
    (uv : V * U = 1) {W : Matrix B C K} {R : Matrix C B K} (wr : W * R = 1) :
    Range (U * F * W) (U * P * V) := by
  obtain ⟨T,r⟩ := h.spans
  refine ⟨?_,R * T * V,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ V U,uv,
      Matrix.mul_one,Matrix.mul_assoc U P F,h.acts]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ W R,wr,
    Matrix.mul_one,Matrix.mul_assoc U F T,r]

theorem Scan.of_cut [Fintype I] {E : I → Matrix A A K}
    (hp : (∑ i, E i) = P) (h : Cut E)
    (a : ∀ i, Range (M i) (Q i))
    (b : ∀ j, Q j = 0 ∨ ∃ i, Q j = E i)
    (c : ∀ i, ∃ j, E i = Q j) : Scan M P Q := by
  subst P
  refine ⟨a,?_,?_,?_⟩
  · intro j
    rcases b j with x|⟨i,x⟩
    · rw [x,Matrix.zero_mul]
    rw [x,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),h.idem]
    exact fun k _ ne => h.orth i k ne.symm
  · intro j k
    rcases b j with x|⟨i,x⟩
    · exact .inr (by rw [x,Matrix.zero_mul])
    rcases b k with y|⟨l,y⟩
    · exact .inr (by rw [y,Matrix.mul_zero])
    by_cases z : i = l
    · exact .inl (by rw [x,z,y])
    exact .inr (by rw [x,y,h.orth i l z])
  intro T u
  rw [Matrix.mul_sum]
  exact Finset.sum_eq_zero fun i _ => by
    obtain ⟨j,hj⟩ := c i
    rw [hj,u]

theorem Cut_change [DecidableEq A] {E : I → Matrix A A K}
    (h : Cut E) (vu : V * U = 1) : Cut (fun i => U * E i * V) := by
  have eq (i j) : U * E i * V * (U * E j * V) = U * (E i * E j) * V := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V U,vu,Matrix.one_mul]
  refine ⟨fun i => by rw [eq,h.idem],fun i j ne => by
    rw [eq,h.orth _ _ ne,Matrix.mul_zero,Matrix.zero_mul],?_⟩
  intro i e
  have x := congrArg (fun T => V * T * U) e
  simp only [← Matrix.mul_assoc,vu,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul] at x
  rw [Matrix.mul_assoc,vu,Matrix.mul_one] at x
  exact h.live i x

theorem Scan.change [Fintype C] [DecidableEq A] [DecidableEq B] (h : Scan M P Q)
    (uv : V * U = 1) {N : J → Matrix A C K}
    (a : ∀ j, ∃ (W : Matrix B C K) (R : Matrix C B K), W * R = 1 ∧
      N j = U * M j * W) :
    Scan N (U * P * V) (fun i => U * Q i * V) := by
  have e (T R : Matrix A A K) : U * T * V * (U * R * V) = U * (T * R) * V := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V U,uv,Matrix.one_mul]
  refine ⟨?_,fun i => by rw [e,h.inside],?_,?_⟩
  · intro i
    obtain ⟨W,R,l,q⟩ := a i
    rw [q]
    exact (h.support i).change uv l
  · intro i j
    rcases h.disjoint i j with q|q
    · exact .inl (by rw [q])
    exact .inr (by rw [e,q,Matrix.mul_zero,Matrix.zero_mul])
  intro T l
  have y := h.complete (T * U) (fun i => by
    have p := congrArg (· * U) (l i)
    simp only [Matrix.mul_assoc,uv,Matrix.mul_one,Matrix.zero_mul] at p
    rwa [Matrix.mul_assoc])
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,y,Matrix.zero_mul]

end Holant.Oracle.Chart.Images
