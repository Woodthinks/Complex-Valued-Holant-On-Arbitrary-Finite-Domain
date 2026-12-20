import Holant.MachineRegisteredProductRangeRead
import Holant.ClassicalUniformCenterGuardCopy
import Holant.MachineRegisteredLineCopyRead

/-! Compute the guarded physical weave and its supported line span in
the same working field as the center and the selected sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  (center : X → Channel.Op ((D × D) × (D × D)))
  (sector : X → Channel.Op (D × D)) (hermitian : ∀ x,(sector x)ᴴ = sector x)
  (M : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (P : ∀ x,Matrix (D × D) (D × D) (K x))
  (readM : MatRead enc e M) (readP : MatRead enc e P)
  (alongM : ∀ x,Along (place x) (center x) ((algebraMap (K x) (L x)).mapMatrix (M x)))
  (alongP : ∀ x,Along (place x) (sector x) ((algebraMap (K x) (L x)).mapMatrix (P x)))

def numericalGuardedWeave (x : X) :=
  (P x ⊗ₖ (P x)ᵀ) * (M x).submatrix centerWeave centerWeave * (P x ⊗ₖ (P x)ᵀ)

include ops readM readP in
omit [DecidableEq D] in
theorem numericalGuardedWeave_read : MatRead enc e (numericalGuardedWeave M P) := by
  have readGuard := MatRead.pair ops readP readP.tr
  have readWeave : MatRead enc e (fun x => (M x).submatrix centerWeave centerWeave) :=
    fun i j => readM (centerWeave i) (centerWeave j)
  exact MatRead.mul ops (MatRead.mul ops readGuard readWeave) readGuard

include hermitian alongM alongP in
theorem numericalGuardedWeave_along (x : X) :
    Along (place x) (Channel.paired (sector x) (sector x) * lineWeave (center x) *
      Channel.paired (sector x) (sector x))
      ((algebraMap (K x) (L x)).mapMatrix (numericalGuardedWeave M P x)) := by
  have guard : Along (place x) (Channel.paired (sector x) (sector x))
      (((algebraMap (K x) (L x)).mapMatrix (P x)) ⊗ₖ
        (((algebraMap (K x) (L x)).mapMatrix (P x))ᵀ)) := by
    rw [Channel.paired,hermitian]
    exact along_pair (alongP x) (alongP x).transpose
  have woven : Along (place x) (lineWeave (center x))
      (((algebraMap (K x) (L x)).mapMatrix (M x)).submatrix centerWeave centerWeave) := by
    obtain ⟨W,hW,hN⟩ := alongM x
    refine ⟨W.submatrix centerWeave centerWeave,?_,?_⟩
    · change (W.map (place x).A.subtype).submatrix centerWeave centerWeave = _
      rw [hW]
      rfl
    · change (W.map (place x).reduce).submatrix centerWeave centerWeave = _
      rw [hN]
  have h := (guard.mul woven).mul guard
  let ι := algebraMap (K x) (L x)
  have pair : ι.mapMatrix (P x ⊗ₖ (P x)ᵀ) = ι.mapMatrix (P x) ⊗ₖ (ι.mapMatrix (P x))ᵀ := by
    ext i j
    exact map_mul ι _ _
  rw [numericalGuardedWeave,map_mul,map_mul,pair]
  exact h

variable {I : X → Type} [∀ x,Fintype (I x)] [∀ x,DecidableEq (I x)]
  (line : ∀ x,I x → Channel.Op (D × D))
  (lineSectors : ∀ x,Conditional.Sectors (line x))
  (lineTrace : ∀ x i,Matrix.trace (line x i) = 1)
  (c : X → ℂ) (u : ∀ x,K x) (readScalar : e.Item false (fun _ => True) enc u)
  (live : ∀ x,u x ≠ 0)
  (scalar : ∀ x,Scalar (place x) (c x) (algebraMap (K x) (L x) (u x)))
  (matched : ∀ x,Channel.paired (sector x) (sector x) * lineWeave (center x) *
    Channel.paired (sector x) (sector x) = c x • ∑ i,Channel.outer (line x i))

include ops hermitian readM readP alongM alongP readScalar live scalar matched in
omit [(x : X) → DecidableEq (I x)] in
/-- The `matched` certificate of the physical controlled weave yields
the exact line span as an ordinary readable matrix. -/
theorem guarded_weave_span_read :
    ∃ Q : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x),
      MatRead enc e Q ∧ ∀ x,Along (place x) (∑ i,Channel.outer (line x i))
        ((algebraMap (K x) (L x)).mapMatrix (Q x)) := by
  let P₀ := fun x => ∑ i,Channel.outer (line x i)
  let W := numericalGuardedWeave M P
  have readW : MatRead enc e W := numericalGuardedWeave_read ops M P readM readP
  have alongW (x : X) : Along (place x) (c x • P₀ x)
      ((algebraMap (K x) (L x)).mapMatrix (W x)) := by
    rw [← matched x]
    exact numericalGuardedWeave_along place center sector hermitian M P alongM alongP x
  let Q x := (u x)⁻¹ • W x
  refine ⟨Q,MatRead.smul ops readW (ops.inv readScalar),?_⟩
  intro x
  have nonzero : algebraMap (K x) (L x) (u x) ≠ 0 :=
    (map_ne_zero (algebraMap (K x) (L x))).mpr (live x)
  have h := (alongW x).unscale (scalar x) nonzero
  let ι := algebraMap (K x) (L x)
  have term : ι.mapMatrix (Q x) = (ι (u x))⁻¹ • ι.mapMatrix (W x) := by
    ext i j
    change ι ((u x)⁻¹ * W x i j) = (ι (u x))⁻¹ * ι (W x i j)
    rw [map_mul,map_inv₀]
  rw [term]
  exact h

variable (rankOne : ∀ x i,∃ (v : (D × D) → ℂ) (z : ℂ),star z = z ∧
    line x i = z • Matrix.vecMulVec v (star v))
  (specialized : ∀ x,I x → Matrix (D × D) (D × D) (L x))
  (alongLine : ∀ x i,Along (place x) (line x i) (specialized x i))

include ops hermitian readM readP alongM alongP readScalar live scalar matched rankOne alongLine in
omit [(x : X) → DecidableEq (I x)] in
/-- The output of the guarded prefix is the readable copy tensor of
the exact physical selected lines, including singleton branches. -/
theorem guarded_weave_copy_read :
    ∃ V : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x),
      MatRead enc e V ∧ ∀ x,
        Along (place x) (Cut.copy (line x)) ((algebraMap (K x) (L x)).mapMatrix (V x)) ∧
        ((algebraMap (K x) (L x)).mapMatrix (V x)) = Cut.copy (specialized x) := by
  obtain ⟨span,readSpan,alongSpan⟩ := guarded_weave_span_read ops place center sector hermitian M P
    readM readP alongM alongP line c u readScalar live scalar matched
  have copy := copy_read_of_line_span place line rankOne span readSpan alongSpan
  refine ⟨fun x => reverseLast (span x),copy.1,?_⟩
  intro x
  exact ⟨copy.2 x,copy_matches_specialized_lines place line rankOne span readSpan alongSpan
    specialized alongLine x⟩

end Holant.Oracle.Chart.RegisteredArithmetic
