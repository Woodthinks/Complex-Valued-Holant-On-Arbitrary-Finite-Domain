import Holant.ClassicalUniformCenterMatrixCompression
import Holant.ClassicalUniformCenterSlotScalar
import Holant.ClassicalUniformCenterGuardCopy

/-! A scalar center on any physical slot yields its unique identity
line and an exact copy gate, with no projective packet on that branch. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

def identityLine : Op (X × X) := Route.line (pack (U * Uᴴ))

theorem identityLine_trace (isometry : Uᴴ * U = 1) : trace (identityLine U) = 1 := by
  rw [identityLine,identity_line_outer U isometry,Matrix.trace_smul,Channel.outer,
    Matrix.trace_vecMulVec,dotProduct_comm,pack_trace]
  have hermitian : (U * Uᴴ)ᴴ = U * Uᴴ := by simp [Matrix.conjTranspose_mul]
  have square : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,isometry,Matrix.one_mul]
  rw [hermitian,square,Matrix.trace_mul_comm,isometry,Matrix.trace_one]
  rw [smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem identityLine_live (isometry : Uᴴ * U = 1) : identityLine U ≠ 0 := by
  intro zero
  have trace := identityLine_trace U isometry
  rw [zero,Matrix.trace_zero] at trace
  exact zero_ne_one trace

theorem identityLine_sectors (isometry : Uᴴ * U = 1) :
    Conditional.Sectors (fun _ : Unit => identityLine U) := by
  exact ⟨fun _ => (Route.line_pos _).isHermitian.eq,fun _ => Route.line_idem _,
    fun x y ne => (ne (Subsingleton.elim x y)).elim,fun _ => identityLine_live U isometry⟩

theorem identityLine_rankOne (isometry : Uᴴ * U = 1) :
    ∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      identityLine U = c • Matrix.vecMulVec v (star v) := by
  refine ⟨pack (U * Uᴴ),(Fintype.card (A × B) : ℂ)⁻¹,?_,?_⟩
  · simp
  · exact identity_line_outer U isometry

def identityWeaveWeight (c : ℂ) : ℂ :=
  c * (((Fintype.card A : ℂ) * (Fintype.card B : ℂ)⁻¹) *
    star ((Fintype.card A : ℂ) * (Fintype.card B : ℂ)⁻¹))

omit [DecidableEq A] [DecidableEq B] in
theorem identityWeaveWeight_ne {c : ℂ} (live : c ≠ 0) :
    identityWeaveWeight (A := A) (B := B) c ≠ 0 := by
  have a : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have b : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have k : (Fintype.card A : ℂ) * (Fintype.card B : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero a (inv_ne_zero b)
  exact mul_ne_zero live (mul_ne_zero k (star_ne_zero.mpr k))

theorem guarded_scalar_identity (isometry : Uᴴ * U = 1) (c : ℂ) :
    paired (space U) (space U) * lineWeave (c • outer (space U)) *
      paired (space U) (space U) = identityWeaveWeight (A := A) (B := B) c •
        outer (identityLine U) := by
  rw [lineWeave_smul,Matrix.mul_smul,Matrix.smul_mul,
    guarded_weave_outer (space U) (space_positive U).isHermitian.eq,
    compressed_network_identity_line U isometry,UniformCenter.outer_smul,smul_smul]
  rfl

end Holant.Pauli.Slot.Hilbert

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {A B : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ)

include H in
/-- The same gate copies the unique identity line on every scalar
branch, with sector dimensions and spectators allowed to vary. -/
theorem controls_scalar_identity_copy (isometry : ∀ j,(U j)ᴴ * U j = 1)
    (M : h.J → Op ((X × X) × (X × X))) (c : h.J → ℂ)
    (live : ∀ j,c j ≠ 0) (positive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) (fun j => space (U j)))
    (shape : ∀ j,M j = c j • outer (space (U j))) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun j =>
      Register.control (fun _ : Unit => identityLine (U j))
        (fun _ : Unit => identityLine (U j))) := by
  apply controls_guarded_weave_copy H h P (fun j (_ : Unit) => identityLine (U j))
    (fun j => space (U j)) M positive centerGate sectorGate
    (fun j => (space_positive (U j)).isHermitian.eq)
    (fun j => identityLine_sectors (U j) (isometry j))
    (fun j _ => identityLine_trace (U j) (isometry j))
    (fun j _ => identityLine_rankOne (U j) (isometry j))
    (fun j => identityWeaveWeight (A := A j) (B := B j) (c j))
    (fun j => identityWeaveWeight_ne (live j))
  intro j
  simpa [shape j] using guarded_scalar_identity (U j) (isometry j) (c j)

end Holant.Pauli.History
