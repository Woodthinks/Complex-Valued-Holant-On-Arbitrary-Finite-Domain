import Holant.RankFamily
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Amplification on the two tensor factors of the same physical pair. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Channel.Register Matrix
open scoped Kronecker
variable {X : Type} [Fintype X] [DecidableEq X]

def side (b : Bool) (M : Mat X) : Mat (X × X) :=
  if b then 1 ⊗ₖ M else M ⊗ₖ 1

theorem side_mul (b : Bool) (M N : Mat X) : side b (M*N) = side b M * side b N := by
  cases b <;> simp only [side,Bool.false_eq_true,ite_false,ite_true,← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype X] in
theorem alg_one : Alg (1 : Mat X) := by
  intro i j
  rw [one_apply]
  split
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

omit [Fintype X] [DecidableEq X] in
theorem alg_pair {M N : Mat X} (h : Alg M) (g : Alg N) : Alg (M ⊗ₖ N) :=
  fun i j => (h i.1 j.1).mul (g i.2 j.2)

theorem side_transform (b : Bool) : Transform (side (X := X) b) where
  mul := side_mul b
  alg M h := by
    cases b
    · exact alg_pair h alg_one
    · exact alg_pair alg_one h
  continuous S M h := by
    apply cone_substitution (f := fun v => tab (side b (mat v))) _ _ _ h
    · rintro ⟨⟨i,j⟩,⟨u,v⟩⟩
      cases b
      · exact (Regular.var (i,u)).mul (Regular.const _)
      · exact (Regular.const _).mul (Regular.var (j,v))
    · intro v _ a
      refine ⟨a,?_⟩
      change tab (side b (a • mat v)) = tab (a • side b (mat v))
      cases b <;> simp only [side,Bool.false_eq_true,ite_false,ite_true,Matrix.smul_kronecker,
        Matrix.kronecker_smul]
    · rintro _ ⟨B,hB,rfl⟩
      exact subset_cone _ ⟨_,⟨B,hB,rfl⟩,rfl⟩

theorem sides {E : Set (Mat (X × X)) → Prop} {R : Submonoid (Mat X)}
    {L : Submonoid (Mat (X × X))} (s : Source E L) (h : Common (Carr R))
    (e : ∀ b, ∀ M ∈ R, side b M ∈ L)
    {P : Mat X} (hp : P*P = P) (hn : P ≠ 0) (hc : Seen R P) (ha : Alg P) :
    ∃ T : Submonoid (Mat (X × X)), L ≤ T ∧ Source E T ∧ (∀ M ∈ T, Seen L M) ∧
      ∃ Q : Mat X, Q*Q = Q ∧ Q ⊗ₖ Q ∈ T ∧ Nonempty (Wire R P Q) := by
  let H (U : Set (Mat X)) := Transport L side (Inside L E) U
  have ht : Source H R := ⟨transport_rule side_transform,⟨L,le_rfl,s.inside,e⟩,h⟩
  obtain ⟨T,_,t,_,Q,hQ,he,w⟩ := ht.compressed hp hn hc ha
  obtain ⟨B,l,u,k⟩ := t.eval
  have q : Q ⊗ₖ Q ∈ B := by
    have z := B.mul_mem (k false _ hQ) (k true _ hQ)
    change (Q ⊗ₖ (1 : Mat X)) * ((1 : Mat X) ⊗ₖ Q) ∈ B at z
    rwa [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one] at z
  exact ⟨B,l,⟨s.rule,u.eval.1,u.field⟩,u.eval.2,Q,he,q,w⟩

end Holant.Rank
