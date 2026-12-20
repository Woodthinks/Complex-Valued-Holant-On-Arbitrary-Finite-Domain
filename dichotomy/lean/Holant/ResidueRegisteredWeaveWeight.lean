import Holant.ResidueRegisteredCenterRegular
import Holant.ClassicalUniformCenterSlotScalar
import Holant.ClassicalUniformCenterSelectedCopy
import Holant.ResidueRegisteredNormalizer
import Holant.ClassicalUniformCenterMatrixCompression
import Holant.ClassicalUniformCenterMixedCopy

/-! The proper-block guarded weave has one coefficient on both
complete and scalar branches: the inverse square spectator dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Descent Oracle.Chart.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {A B I K : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I] [Field K]
  (T : Projective A I) (ν : Place K)

include T in
omit [DecidableEq B] in
theorem scalarWeaveWeight_spectator
    (normal : History.normalizer A B = (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹) :
    scalarWeaveWeight (A := A) (B := B) (I := I) = (Fintype.card B : ℂ)⁻¹ ^ 2 := by
  have ha : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold scalarWeaveWeight
  rw [normal,T.cardinality]
  simp only [Nat.cast_pow,star_mul,star_inv₀,star_natCast,star_pow]
  field_simp [ha,hb]

include T in
omit [DecidableEq B] in
theorem scalarWeaveWeight_scalar {p : ℕ} [CharP K p]
    (normal : History.normalizer A B = (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹)
    (small : Fintype.card B < p) :
    Scalar ν (scalarWeaveWeight (A := A) (B := B) (I := I))
      ((Fintype.card B : K)⁻¹ ^ 2) ∧ (Fintype.card B : K)⁻¹ ^ 2 ≠ 0 := by
  have positive : 0 < Fintype.card B := Fintype.card_pos
  have nonzero : (Fintype.card B : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p _).mp zero))
  rw [scalarWeaveWeight_spectator T normal]
  exact ⟨((Scalar.nat ν (Fintype.card B)).inv nonzero).pow 2,pow_ne_zero 2 (inv_ne_zero nonzero)⟩

include T in
omit [DecidableEq B] in
theorem completeWeaveWeight_scalar {p : ℕ} [CharP K p]
    (normal : History.normalizer A B = (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹)
    (small : Fintype.card B < p) :
    Scalar ν (completeWeaveWeight (A := A) (B := B) (I := I))
      ((Fintype.card B : K)⁻¹ ^ 2) ∧ (Fintype.card B : K)⁻¹ ^ 2 ≠ 0 := by
  rw [← scalarWeaveWeight_eq_complete (A := A) (B := B) (I := I)]
  exact scalarWeaveWeight_scalar T ν normal small

include T in
omit [DecidableEq B] in
theorem selectedWeaveWeight_scalar {p : ℕ} [CharP K p]
    (small : Fintype.card B < p) :
    Scalar ν (scalarWeaveWeight (A := A) (B := B) (I := I))
      ((Fintype.card B : K)⁻¹ ^ 2) ∧ (Fintype.card B : K)⁻¹ ^ 2 ≠ 0 :=
  scalarWeaveWeight_scalar T ν (packet_normalizer_eq (A := A) (B := B)) small

variable {X : Type} [Fintype X] [DecidableEq X]
  (U : Matrix X (A × B) ℂ)

omit [DecidableEq X] in
/-- The registered and singleton identity branches satisfy one common
guarded-weave equation with the same coefficient. -/
theorem guarded_selected_packet (isometry : Uᴴ * U = 1) (complete : Bool) :
    let lines := UniformCenter.selectedLine complete (packetLine U T) (packetLine U T 0)
    Channel.paired (space U) (space U) *
      UniformCenter.lineWeave (UniformCenter.cornerState (packetLine U T)
        (Fintype.card I : ℂ)⁻¹ complete) * Channel.paired (space U) (space U) =
      scalarWeaveWeight (A := A) (B := B) (I := I) • ∑ i,Channel.outer (lines i) := by
  cases complete
  · dsimp only
    let _ : Unique (UniformCenter.LineIndex false I) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    simpa [UniformCenter.cornerState,UniformCenter.selectedLine,packetLine_total] using guarded_scalar_packet U T isometry
  · rw [scalarWeaveWeight_eq_complete (A := A) (B := B) (I := I)]
    simpa [UniformCenter.selectedLine,UniformCenter.LineIndex,UniformCenter.cornerState] using
      guarded_complete_packet U T isometry

omit [DecidableEq A] [DecidableEq B] in
theorem compressed_identity_scale_scalar {p : ℕ} [CharP K p]
    (smallA : Fintype.card A < p) (smallB : Fintype.card B < p) :
    Scalar ν ((Fintype.card A : ℂ) * (Fintype.card B : ℂ)⁻¹)
      ((Fintype.card A : K) * (Fintype.card B : K)⁻¹) ∧
      (Fintype.card A : K) * (Fintype.card B : K)⁻¹ ≠ 0 := by
  have ha : (Fintype.card A : K) ≠ 0 := by
    intro zero
    exact smallA.not_ge (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))
  have hb : (Fintype.card B : K) ≠ 0 := by
    intro zero
    exact smallB.not_ge (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))
  obtain ⟨a,ca,ra⟩ := Scalar.nat ν (Fintype.card A)
  obtain ⟨b,cb,rb⟩ := (Scalar.nat ν (Fintype.card B)).inv hb
  refine ⟨⟨a*b,?_,?_⟩,mul_ne_zero ha (inv_ne_zero hb)⟩
  · simp only [map_mul,ca,cb]
  · simp only [map_mul,ra,rb]

omit [DecidableEq A] [DecidableEq B] in
theorem identityWeaveWeight_canonical :
    identityWeaveWeight (A := A) (B := B) ((Fintype.card A : ℂ)⁻¹ ^ 2) =
      (Fintype.card B : ℂ)⁻¹ ^ 2 := by
  have ha : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold identityWeaveWeight
  simp only [star_mul,star_inv₀,star_natCast]
  field_simp [ha,hb]

omit [DecidableEq A] [DecidableEq B] in
theorem identityWeaveWeight_scalar {p : ℕ} [CharP K p] (small : Fintype.card B < p) :
    Scalar ν (identityWeaveWeight (A := A) (B := B) ((Fintype.card A : ℂ)⁻¹ ^ 2))
      ((Fintype.card B : K)⁻¹ ^ 2) ∧ (Fintype.card B : K)⁻¹ ^ 2 ≠ 0 := by
  have nonzero : (Fintype.card B : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))
  rw [identityWeaveWeight_canonical (A := A) (B := B)]
  exact ⟨((Scalar.nat ν (Fintype.card B)).inv nonzero).pow 2,pow_ne_zero 2 (inv_ne_zero nonzero)⟩

omit [DecidableEq B] in
theorem mixedWeaveWeight_canonical (complete : Bool) (T' : complete = true → Projective A I) :
    UniformCenter.mixedWeaveWeight (A := A) (B := B) (I := I)
        ((Fintype.card A : ℂ)⁻¹ ^ 2) complete = (Fintype.card B : ℂ)⁻¹ ^ 2 := by
  cases complete
  · exact identityWeaveWeight_canonical (A := A) (B := B)
  · change completeWeaveWeight (A := A) (B := B) (I := I) = _
    rw [← scalarWeaveWeight_eq_complete (A := A) (B := B) (I := I)]
    exact scalarWeaveWeight_spectator (T' rfl) (packet_normalizer_eq (A := A) (B := B))

omit [DecidableEq B] in
theorem mixedWeaveWeight_scalar {p : ℕ} [CharP K p] (small : Fintype.card B < p)
    (complete : Bool) (T' : complete = true → Projective A I) :
    Scalar ν (UniformCenter.mixedWeaveWeight (A := A) (B := B) (I := I)
        ((Fintype.card A : ℂ)⁻¹ ^ 2) complete) ((Fintype.card B : K)⁻¹ ^ 2) ∧
      (Fintype.card B : K)⁻¹ ^ 2 ≠ 0 := by
  rw [mixedWeaveWeight_canonical complete T']
  have nonzero : (Fintype.card B : K) ≠ 0 := by
    intro zero
    exact small.not_ge (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))
  exact ⟨((Scalar.nat ν (Fintype.card B)).inv nonzero).pow 2,pow_ne_zero 2 (inv_ne_zero nonzero)⟩

end Holant.Pauli.Slot.Hilbert
