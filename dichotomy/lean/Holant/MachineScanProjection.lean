import Holant.MachineScanTrace

/-! Completeness of the trace-projection certificate over any field. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Field K]
  [DecidableEq X] [DecidableEq Y] {P D : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K} {F : Matrix (X × Y) Z K}



variable [Fintype Z] {G : Matrix Z (X × Y) K} {T : Matrix X X K}

structure Record (F : Matrix (X × Y) Z K) (G : Matrix Z (X × Y) K)
    (T P : Matrix X X K) (Q : Matrix (X × X) (X × X) K) : Prop where
  inverse : firstTrace (F * G) * T = P
  flip : ∀ i j k l, Q (i,k) (j,l) = Q (k,i) (l,j)
  acts : ∀ i j, Supported F P (readPair Q (Matrix.single i j 1))
  fixed : ∀ i j, readPair Q (sample (F * G) T (Matrix.single i j 1)) =
      sample (F * G) T (Matrix.single i j 1)

omit [Fintype Z] in
theorem supported_zero : Supported F P 0 := by
  exact ⟨Matrix.zero_mul _,0,by simp⟩

omit [Fintype Z] in
theorem supported_add {E : Matrix X X K} (a : Supported F P D) (b : Supported F P E) :
    Supported F P (D + E) := by
  obtain ⟨u,A,g⟩ := a
  obtain ⟨v,B,h⟩ := b
  exact ⟨by rw [Matrix.add_mul,u,v],A+B,by
    rw [Matrix.add_kronecker,Matrix.kronecker_add,Matrix.add_mul,Matrix.add_mul,g,h]⟩

omit [Fintype Z] in
theorem supported_smul (a : Supported F P D) (c : K) : Supported F P (c • D) := by
  obtain ⟨u,A,g⟩ := a
  exact ⟨by rw [Matrix.smul_mul,u],c • A,by
    rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.smul_mul,Matrix.smul_mul,g]⟩

namespace Record
variable (h : Record F G T P Q)
include h

theorem into (U : Matrix X X K) : Supported F P (readPair Q U) := by
  induction U using Matrix.induction_on' with
  | h_zero => rw [read_zero]; exact supported_zero
  | h_add _ _ a b => rw [read_add]; exact supported_add a b
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : K) = Matrix.single i j c by simp,read_smul]
    exact supported_smul (h.acts i j) c

omit h [DecidableEq Y] in
theorem sample_add (U V : Matrix Y Y K) :
    sample (F * G) T (U + V) = sample (F * G) T U + sample (F * G) T V := by
  simp only [sample,Matrix.kronecker_add,Matrix.add_mul]
  have e (A B : Matrix (X × Y) (X × Y) K) : firstTrace (A + B) =
      firstTrace A + firstTrace B := by
    ext i j
    simp [firstTrace,Finset.sum_add_distrib]
  rw [e,Matrix.add_mul]

omit h [DecidableEq Y] in
theorem sample_smul (U : Matrix Y Y K) (c : K) :
    sample (F * G) T (c • U) = c • sample (F * G) T U := by
  simp only [sample,Matrix.kronecker_smul,Matrix.smul_mul]
  have e (A : Matrix (X × Y) (X × Y) K) : firstTrace (c • A) =
      c • firstTrace A := by
    ext i j
    simp [firstTrace,Finset.mul_sum]
  rw [e,Matrix.smul_mul]

theorem fixes (V : Matrix Y Y K) :
    readPair Q (sample (F * G) T V) = sample (F * G) T V := by
  induction V using Matrix.induction_on' with
  | h_zero =>
    rw [← show (0:K) • (0 : Matrix Y Y K) = 0 by simp,sample_smul,zero_smul,read_zero]
  | h_add _ _ a b => rw [sample_add,read_add,a,b]
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : K) = Matrix.single i j c by simp,
      sample_smul,read_smul,h.fixed]

theorem identity (z : Supported F P D) : readPair Q D = D := by
  obtain ⟨u,V,v⟩ := z
  have e : sample (F * G) T V = D := by
    rw [sample,← Matrix.mul_assoc,← v,Matrix.mul_assoc,partial_action,
      Matrix.mul_assoc,h.inverse,u]
  exact e ▸ h.fixes V

theorem fit (U : Matrix X X K) : Fits (Supported F P) U (readPair Q U) :=
  ⟨h.into U,fun _ r => (symmetric h.flip _ _).trans (by rw [h.identity r])⟩

theorem projected : Projection (Supported F P) Q := by
  intro U N
  refine ⟨fun r => ?_,fun e => e.symm ▸ h.fit U⟩
  ext i j
  let B := Matrix.single j i (1 : K)
  have s := r.2 _ (h.into B)
  rw [← symmetric h.flip,← symmetric h.flip,h.identity r.1] at s
  rw [Matrix.trace_mul_comm,Matrix.trace_mul_comm (readPair Q U)] at s
  simpa only [B,Matrix.trace_single_mul,one_smul] using s

end Record
end Holant.Oracle.Chart.Transfer
