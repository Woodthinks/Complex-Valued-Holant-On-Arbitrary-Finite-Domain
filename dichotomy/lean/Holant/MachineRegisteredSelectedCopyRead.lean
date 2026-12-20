import Holant.MachineRegisteredLineCopyRead
import Holant.ClassicalUniformCenterSelectedCopy

/-! The controlled complete-or-identity line packet has one numerical
copy, using the same variable-length line names on both sides. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer UniformCenter
open scoped Classical

variable {A X : Type} [Fintype A] [DecidableEq A] {enc : X → Word}
  {F L : X → Type} [∀ x,Field (F x)] [∀ x,Field (L x)] [∀ x,Algebra (F x) (L x)]
  {e : Index F} (place : ∀ x,Place (L x))
  {I : X → Type} [∀ x,Fintype (I x)] (complete : X → Bool)
  (packet : ∀ x,I x → Channel.Op A) (identity : X → Channel.Op A)
  (packetRank : ∀ x i,∃ (v : A → ℂ) (c : ℂ),star c = c ∧
    packet x i = c • Matrix.vecMulVec v (star v))
  (identityRank : ∀ x,∃ (v : A → ℂ) (c : ℂ),star c = c ∧
    identity x = c • Matrix.vecMulVec v (star v))
  (span : ∀ x,Matrix (A × A) (A × A) (F x)) (read : MatRead enc e span)
  (along : ∀ x,Along (place x)
    (if complete x then ∑ i,Channel.outer (packet x i) else Channel.outer (identity x))
    ((algebraMap (F x) (L x)).mapMatrix (span x)))

def selectedLines (x : X) : LineIndex (complete x) (I x) → Channel.Op A :=
  selectedLine (complete x) (packet x) (identity x)

include packetRank identityRank in
omit [Fintype A] [DecidableEq A] [(x : X) → Fintype (I x)] in
theorem selectedLines_rank (x : X) (i : LineIndex (complete x) (I x)) :
    ∃ (v : A → ℂ) (c : ℂ),star c = c ∧
      selectedLines complete packet identity x i = c • Matrix.vecMulVec v (star v) := by
  revert i
  unfold selectedLines
  generalize complete x = flag
  cases flag
  · exact fun _ => identityRank x
  · exact packetRank x

include packetRank identityRank read along in
theorem selected_copy_read :
    MatRead enc e (fun x => reverseLast (span x)) ∧
    ∀ x,Along (place x) (Cut.copy (selectedLines complete packet identity x))
      ((algebraMap (F x) (L x)).mapMatrix (reverseLast (span x))) := by
  apply copy_read_of_line_span place (selectedLines complete packet identity)
    (selectedLines_rank complete packet identity packetRank identityRank) span read
  intro x
  simpa only [selectedLines,selectedLine_span] using along x

include packetRank identityRank read along in
theorem selected_copy_matches
    (lines : ∀ x,LineIndex (complete x) (I x) → Matrix A A (L x))
    (alongLine : ∀ x i,Along (place x) (selectedLines complete packet identity x i) (lines x i))
    (x : X) : ((algebraMap (F x) (L x)).mapMatrix (reverseLast (span x))) = Cut.copy (lines x) := by
  apply copy_matches_specialized_lines place (selectedLines complete packet identity)
    (selectedLines_rank complete packet identity packetRank identityRank) span read
  · intro y
    simpa only [selectedLines,selectedLine_span] using along y
  · exact alongLine

end Holant.Oracle.Chart.RegisteredArithmetic
