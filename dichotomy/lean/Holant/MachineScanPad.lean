import Holant.MachineScanRational
import Holant.MachineCutMany

/-! Adding zero table slots, together with an entrywise certificate
for the copy tensor of the distinct nonzero outputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


variable {J' : Type} {F' : J' → Matrix A B K} {Q' : J' → Matrix A A K}

theorem Scan.inflate (h : Scan F P Q) (u : Enumerates Q S)
    (a : ∀ j, (F' j = 0 ∧ Q' j = 0) ∨ ∃ i, F' j = F i ∧ Q' j = Q i)
    (b : ∀ i, ∃ j, Q' j = Q i) :
    Scan F' P Q' ∧ Enumerates Q' S := by
  have r (i) : Q' i = 0 ∨ ∃ j, Q' i = Q j := by
    rcases a i with ⟨_,z⟩|⟨j,_,z⟩
    · exact .inl z
    exact .inr ⟨j,z⟩
  constructor
  · constructor
    · intro i
      rcases a i with ⟨z,t⟩|⟨j,z,t⟩
      · rw [z,t]; exact ⟨Matrix.zero_mul _,0,Matrix.zero_mul _⟩
      rw [z,t]; exact h.support j
    · intro i
      rcases r i with z|⟨j,t⟩
      · rw [z,Matrix.zero_mul]
      rw [t,h.inside]
    · intro i j
      rcases r i with z|⟨k,t⟩
      · exact .inr (by rw [z,Matrix.zero_mul])
      rcases r j with z|⟨l,w⟩
      · exact .inr (by rw [z,Matrix.mul_zero])
      rw [t,w]
      exact h.disjoint k l
    · intro U g
      apply h.complete
      intro i
      obtain ⟨j,z⟩ := b i
      rw [← z,g]
  refine ⟨u.cut,fun i => ?_,fun i => ?_⟩
  · rcases r i with z|⟨j,t⟩
    · exact .inl z
    rw [t]; exact u.every j
  obtain ⟨j,r⟩ := u.all i
  obtain ⟨k,q⟩ := b j
  exact ⟨k,r.trans q.symm⟩

variable [DecidableEq A] [Fintype I]

def Certified (P : Matrix A A K) (Q : J → Matrix A A K)
    (D : Matrix (A × A) (A × A) K) : Prop :=
  (P ⊗ₖ (1 : Matrix A A K)) * D = D ∧
    ∀ j, (Q j ⊗ₖ (1 : Matrix A A K)) * D = Q j ⊗ₖ Q j

theorem Enumerates.certified (u : Enumerates Q S) (v : (∑ i, S i) = P)
    (D : Matrix (A × A) (A × A) K) : Certified P Q D ↔ D = Cut.copy S := by
  have p : P ⊗ₖ (1 : Matrix A A K) = ∑ i, S i ⊗ₖ (1 : Matrix A A K) := by
    ext ⟨x,y⟩ ⟨z,t⟩
    rw [← v,Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul,Matrix.sum_apply]
    rfl
  have a (j : J) : (Q j ⊗ₖ (1 : Matrix A A K)) * Cut.copy S = Q j ⊗ₖ Q j := by
    rcases u.every j with z|⟨i,r⟩
    · rw [z,Matrix.zero_kronecker,Matrix.zero_mul,Matrix.zero_kronecker]
    exact r.symm ▸ u.cut.first i
  constructor
  · rintro ⟨w,f⟩
    rw [← w,p,Matrix.sum_mul,Cut.copy]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨j,z⟩ := u.all i
    rw [z,f]
  rintro rfl
  refine ⟨?_,a⟩
  rw [p,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => u.cut.first i

end Holant.Oracle.Chart.Images
