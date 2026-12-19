import Holant.MachineTraceRead

/-!
# Biorthogonal families and the trace projection

A change of coordinates acts simultaneously on both dual families.
No inverse of a Gram matrix needs to be supplied to the evaluator.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart
open Matrix
open scoped Kronecker
variable {I X k : Type} [Fintype I] [Fintype X] [Field k]

def Space (P : I → Matrix X X k) : Submodule k (Matrix X X k) :=
  Submodule.span k (Set.range P)

def kernel (P Q : I → Matrix X X k) := ∑ i, P i ⊗ₖ Q i

variable {P Q : I → Matrix X X k}

theorem assembled (D : Matrix X X k) :
    readPair (kernel P Q) D = ∑ i, trace (Q i * D) • P i := by
  rw [kernel,read_sum]
  simp only [read_product]

omit [Fintype I] [Fintype X] in
theorem marked (i : I) : P i ∈ Space P := Submodule.subset_span ⟨i,rfl⟩

section Pair
variable [DecidableEq I] (pair : ∀ i j, trace (Q i * P j) = if i = j then 1 else 0)
include pair

theorem restore {D : Matrix X X k} (h : D ∈ Space P) :
    readPair (kernel P Q) D = D := by
  rw [assembled]
  unfold Space at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    simp [pair,ite_smul]
  | zero => simp
  | add A B _ _ ha hb =>
    simp only [Matrix.mul_add,Matrix.trace_add,add_smul,Finset.sum_add_distrib,ha,hb]
  | smul c A _ ha =>
    simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,← smul_smul,← Finset.smul_sum,ha]

theorem dual_eval (D : Matrix X X k) {N : Matrix X X k} (h : N ∈ Space Q) :
    trace (readPair (kernel P Q) D * N) = trace (D * N) := by
  unfold Space at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    rw [assembled,Matrix.trace_mul_comm,Matrix.mul_sum,Matrix.trace_sum,
      Matrix.trace_mul_comm D]
    simp [Matrix.mul_smul,Matrix.trace_smul,pair]
  | zero => simp
  | add A B _ _ ha hb =>
    rw [Matrix.mul_add,Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,ha,hb]
  | smul c A _ ha =>
    rw [Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,ha]

theorem projection (both : Space P = Space Q) :
    Projection (fun D => D ∈ Space P) (kernel P Q) := by
  intro D N
  constructor
  · rintro ⟨h,g⟩
    refine (restore pair h).symm.trans ?_
    rw [assembled,assembled]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_mul_comm,Matrix.trace_mul_comm (Q i),g _ (both.symm ▸ marked i)]
  · rintro rfl
    constructor
    · rw [assembled]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (marked i))
    · exact fun E he => dual_eval pair D (both ▸ he)

end Pair
end Holant.Oracle.Chart
