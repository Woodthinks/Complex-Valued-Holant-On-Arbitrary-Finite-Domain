import Holant.MachineRegisteredFuseGram
import Holant.ClassicalUniformCenterLineCopy
import Holant.MachineRelayCopy

/-! Reverse the computed physical line span into its exact copy tensor.
The operation is an index permutation over the working field. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {A K : Type} [Fintype A] [DecidableEq A] [CommSemiring K]

def reverseLast (M : Matrix (A × A) (A × A) K) : Matrix (A × A) (A × A) K :=
  fun p q => M (p.1,q.2) (q.1,p.2)

omit [Fintype A] [DecidableEq A] in
theorem reverseLast_complex (M : Channel.Op (A × A)) :
    reverseLast M = Channel.Register.reverseLast M := rfl

omit [Fintype A] [DecidableEq A] in
theorem reverseLast_map {L : Type} [CommSemiring L] (φ : K →+* L)
    (M : Matrix (A × A) (A × A) K) :
    (reverseLast M).map φ = reverseLast (M.map φ) := rfl

omit [Fintype A] [DecidableEq A] in
theorem along_reverseLast {V : Type} [Field V] {ν : Place V} {M : Channel.Op (A × A)}
    {N : Matrix (A × A) (A × A) V} (h : Along ν M N) :
    Along ν (Channel.Register.reverseLast M) (reverseLast N) := by
  obtain ⟨W,hW,hN⟩ := h
  refine ⟨reverseLast W,?_,?_⟩
  · rw [reverseLast_map,hW,reverseLast_complex]
  · rw [reverseLast_map,hN]

variable {X : Type} {enc : X → Word} {F L : X → Type}
  [∀ x,Field (F x)] [∀ x,Field (L x)] [∀ x,Algebra (F x) (L x)]
  {e : Index F} (place : ∀ x,Place (L x))
  {I : X → Type} [∀ x,Fintype (I x)]
  (Q : ∀ x,I x → Channel.Op A)
  (rankOne : ∀ x i,∃ (v : A → ℂ) (c : ℂ),star c = c ∧
    Q x i = c • Matrix.vecMulVec v (star v))
  (span : ∀ x,Matrix (A × A) (A × A) (F x))
  (read : MatRead enc e span)
  (along : ∀ x,Along (place x) (∑ i,Channel.outer (Q x i))
    ((algebraMap (F x) (L x)).mapMatrix (span x)))

include rankOne read along in
theorem copy_read_of_line_span :
    MatRead enc e (fun x => reverseLast (span x)) ∧
    ∀ x,Along (place x) (Cut.copy (Q x))
      ((algebraMap (F x) (L x)).mapMatrix (reverseLast (span x))) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩
    exact read (a,d) (c,b)
  · intro x
    have h := along_reverseLast (along x)
    rw [Pauli.UniformCenter.reverse_outer_lines (Q x) (rankOne x)] at h
    exact h

include rankOne read along in
/-- The copy obtained from the controlled line span equals the copy of
the individually specialized physical lines, with their original names. -/
theorem copy_matches_specialized_lines
    (lines : ∀ x,I x → Matrix A A (L x))
    (alongLine : ∀ x i,Along (place x) (Q x i) (lines x i)) (x : X) :
    ((algebraMap (F x) (L x)).mapMatrix (reverseLast (span x))) = Cut.copy (lines x) := by
  have copied : Along (place x) (Cut.copy (Q x)) (Cut.copy (lines x)) := by
    unfold Cut.copy
    apply Along.sum
    intro i
    exact along_pair (alongLine x i) (alongLine x i)
  exact Images.same_value ((copy_read_of_line_span place Q rankOne span read along).2 x) copied

end Holant.Oracle.Chart.RegisteredArithmetic
