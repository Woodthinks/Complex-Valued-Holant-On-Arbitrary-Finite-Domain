import Holant.MachineRouteJointSlotVisits

/-! Reciprocal changes of the two native slot frames cancel in the
physical transfer, including the projective scaling of a chosen slice. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart.Transfer
open scoped Classical

variable {X A B K : Type} [Field K] [Fintype A] [Fintype B]
  [decA : DecidableEq A] [DecidableEq B]

/-- Gauge the two endpoints and the paired coefficient together. The
intermediate matrices need only the displayed one-sided inverses. -/
theorem between_gauge_cancel
    (F Fback : Matrix A A K) (G Gback : Matrix B B K)
    (left : Fback * F = 1) (right : Gback * G = 1)
    (M : Matrix A B K) (N : Matrix B A K) :
    between Fback F * between (F * M * Gback) (G * N * Fback) * between G Gback =
      between M N := by
  rw [between_mul,between_mul]
  have hM : (Fback * (F * M * Gback)) * G = M := by
    calc
      _ = (Fback * F) * M * (Gback * G) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [left,right,Matrix.one_mul,Matrix.mul_one]
  have hN : Gback * ((G * N * Fback) * F) = N := by
    calc
      _ = (Gback * G) * N * (Fback * F) := by simp only [Matrix.mul_assoc]
      _ = N := by rw [right,left,Matrix.one_mul,Matrix.mul_one]
  rw [hM,hN]

/-- The same cancellation after embedding into physical matrix space. -/
theorem embedded_bridge_gauge_cancel
    (U : Matrix X (A × A) K) (V : Matrix (B × B) X K)
    (F Fback : Matrix A A K) (G Gback : Matrix B B K)
    (left : Fback * F = 1) (right : Gback * G = 1)
    (M : Matrix A B K) (N : Matrix B A K) :
    (U * between Fback F) * between (F * M * Gback) (G * N * Fback) *
        (between G Gback * V) = U * between M N * V := by
  calc
    _ = U * (between Fback F * between (F * M * Gback) (G * N * Fback) *
        between G Gback) * V := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [between_gauge_cancel F Fback G Gback left right M N]

/-- The machine-computed inverse is the inverse of the same projective
column, with endpoint changes in reverse order. -/
theorem projective_inverse_gauge
    (U Uback M Mback V Vback R N : Matrix A A K) (c : K) (hc : c ≠ 0)
    (u : Uback * U = 1) (v : Vback * V = 1) (m : Mback * M = 1)
    (read : R = c • (U * M * V)) (computed : R * N = 1) :
    N = c⁻¹ • (Vback * Mback * Uback) := by
  have gauge : (Vback * Mback * Uback) * (U * M * V) = 1 := by
    calc
      _ = Vback * (Mback * (Uback * U) * M) * V := by simp only [Matrix.mul_assoc]
      _ = Vback * V := by rw [u,Matrix.mul_one,m,Matrix.mul_one]
      _ = 1 := v
  have inverse : (c⁻¹ • (Vback * Mback * Uback)) * R = 1 := by
    rw [read,Matrix.smul_mul,Matrix.mul_smul,gauge,smul_smul,inv_mul_cancel₀ hc,one_smul]
  calc
    N = (c⁻¹ • (Vback * Mback * Uback)) * R * N := by rw [inverse,Matrix.one_mul]
    _ = c⁻¹ • (Vback * Mback * Uback) := by rw [Matrix.mul_assoc,computed,Matrix.mul_one]

omit [Fintype A] [DecidableEq A] in
/-- Rescaling a slot gauge by a nonzero projective factor leaves the
associated matrix-space gauge unchanged. -/
theorem between_projective_scale (U V : Matrix A A K) (c : K) (hc : c ≠ 0) :
    between (c⁻¹ • U) (c • V) = between U V := by
  ext ⟨a,b⟩ ⟨d,e⟩
  simp only [between,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hc]

theorem projective_gauge_inverse (U V : Matrix A A K) (c : K) (hc : c ≠ 0)
    (inverse : V * U = 1) : (c⁻¹ • V) * (c • U) = 1 := by
  rw [Matrix.smul_mul,Matrix.mul_smul,inverse,smul_smul,inv_mul_cancel₀ hc,one_smul]

omit [DecidableEq A] in
/-- Move the unit factors of a native slice into the already selected
endpoint gauges. -/
theorem projective_pair_compose (R M B U V D E : Matrix A A K) (c z : K)
    (read : R = c • (U * M * V)) (weighted : M = z • (D * B * E)) :
    R = (c * z) • ((U * D) * B * (E * V)) := by
  rw [read,weighted,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  simp only [Matrix.mul_assoc]

theorem gauge_inverse_compose (U Uback D Dback : Matrix A A K)
    (u : Uback * U = 1) (d : Dback * D = 1) :
    (Dback * Uback) * (U * D) = 1 := by
  calc
    _ = Dback * (Uback * U) * D := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [u,Matrix.mul_one,d]

/-- An invertible projectively weighted pair has an invertible middle
matrix; its inverse is obtained from the same numerical reciprocal. -/
theorem projective_middle_inverse
    (R N M U Uback V Vback : Matrix A A K) (c : K)
    (left : Uback * U = 1) (right : V * Vback = 1)
    (weighted : R = c • (U * M * V))
    (rleft : R * N = 1) (rright : N * R = 1) :
    let B := c • (V * N * U)
    M * B = 1 ∧ B * M = 1 := by
  dsimp only
  constructor
  · calc
      M * (c • (V * N * U)) = Uback * (R * N) * U := by
        rw [weighted]
        simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uback U,left,Matrix.one_mul]
      _ = 1 := by rw [rleft,Matrix.mul_one,left]
  · calc
      (c • (V * N * U)) * M = V * (N * R) * Vback := by
        rw [weighted]
        simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
        rw [right,Matrix.mul_one]
      _ = 1 := by rw [rright,Matrix.mul_one,right]

/-- Slot weights drawn from units define reciprocal diagonal gauges. -/
theorem diagonal_units_inverse (u : A → Kˣ) :
    (Matrix.diagonal (fun a => ((u a)⁻¹ : Kˣ).val)) *
        Matrix.diagonal (fun a => (u a).val) = 1 ∧
      Matrix.diagonal (fun a => (u a).val) *
        (Matrix.diagonal (fun a => ((u a)⁻¹ : Kˣ).val)) = 1 := by
  constructor <;> ext a b <;> by_cases h : a = b <;>
    simp [Matrix.mul_apply,Matrix.diagonal_apply,Matrix.one_apply,h]

namespace SlotLift
variable [Fintype X] {P : Matrix X X K} (s : SlotLift P A)

/-- Change the internal letter basis while retaining the same physical
projector and its rectangular embedding. -/
def gauge (F Fback : Matrix A A K) (left : Fback * F = 1) (right : F * Fback = 1) :
    SlotLift P A where
  U := s.U * between Fback F
  V := between F Fback * s.V
  project := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (between Fback F),between_reciprocal F Fback left,
      Matrix.one_mul,s.project]
  inverse := by
    have hd : decA = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    subst decA
    rw [Matrix.mul_assoc,← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul,
      between_reciprocal Fback F right]

/-- A scalar change of reference in the native slot gauge does not
change the resulting physical lift. -/
theorem gauge_projective (F Fback : Matrix A A K) (left : Fback * F = 1)
    (right : F * Fback = 1) (c : K) (hc : c ≠ 0) :
    let scaled := s.gauge (c • F) (c⁻¹ • Fback)
        (projective_gauge_inverse F Fback c hc left)
        (by rw [Matrix.smul_mul,Matrix.mul_smul,right,smul_smul,mul_inv_cancel₀ hc,one_smul])
    scaled.U = (s.gauge F Fback left right).U ∧
      scaled.V = (s.gauge F Fback left right).V := by
  constructor
  · change s.U * between (c⁻¹ • Fback) (c • F) = s.U * between Fback F
    rw [between_projective_scale Fback F c hc]
  · change between (c • F) (c⁻¹ • Fback) * s.V = between F Fback * s.V
    have h := between_projective_scale F Fback c⁻¹ (inv_ne_zero hc)
    simp only [inv_inv] at h
    rw [h]

/-- A physical bridge is unchanged when its two slot lifts and pair
matrix are transformed by the same reciprocal gauges. -/
theorem gauge_bridge {Q : Matrix X X K} (t : SlotLift Q A)
    (F Fback G Gback : Matrix A A K)
    (fleft : Fback * F = 1) (fright : F * Fback = 1)
    (gleft : Gback * G = 1) (gright : G * Gback = 1)
    (M N : Matrix A A K) :
    (s.gauge F Fback fleft fright).bridge (t.gauge G Gback gleft gright)
      (F * M * Gback) (G * N * Fback) = s.bridge t M N := by
  exact embedded_bridge_gauge_cancel s.U t.V F Fback G Gback fleft gleft M N

/-- Absorb a projective scalar into the source slot gauge. -/
theorem projective_gauge_bridge {Q : Matrix X X K} (t : SlotLift Q A)
    (F Fback G Gback : Matrix A A K)
    (fleft : Fback * F = 1) (fright : F * Fback = 1)
    (gleft : Gback * G = 1) (gright : G * Gback = 1)
    (M N R Rback : Matrix A A K) (c : K) (hc : c ≠ 0)
    (pair : R = c • (F * M * Gback))
    (inverse : Rback = c⁻¹ • (G * N * Fback)) :
    (s.gauge (c • F) (c⁻¹ • Fback)
      (projective_gauge_inverse F Fback c hc fleft)
      (by rw [Matrix.smul_mul,Matrix.mul_smul,fright,smul_smul,
        mul_inv_cancel₀ hc,one_smul])).bridge
      (t.gauge G Gback gleft gright) R Rback = s.bridge t M N := by
  rw [pair,inverse]
  have left' := projective_gauge_inverse F Fback c hc fleft
  have right' : (c • F) * (c⁻¹ • Fback) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,fright,smul_smul,mul_inv_cancel₀ hc,one_smul]
  have result := s.gauge_bridge t (c • F) (c⁻¹ • Fback) G Gback left' right' gleft gright M N
  simpa only [Matrix.smul_mul,Matrix.mul_smul] using result
/-- Both directions of a physical pure connector can be written using
the same projectively transformed slice and inverse. -/
theorem projective_gauge_bridge_pair {Q : Matrix X X K} (t : SlotLift Q A)
    (F Fback G Gback : Matrix A A K)
    (fleft : Fback * F = 1) (fright : F * Fback = 1)
    (gleft : Gback * G = 1) (gright : G * Gback = 1)
    (M N R Rback : Matrix A A K) (c : K) (hc : c ≠ 0)
    (pair : R = c • (F * M * Gback))
    (inverse : Rback = c⁻¹ • (G * N * Fback)) :
    ∃ (s' : SlotLift P A) (t' : SlotLift Q A),
      s'.bridge t' R Rback = s.bridge t M N ∧
      t'.bridge s' Rback R = t.bridge s N M := by
  have fscaled : (c⁻¹ • Fback) * (c • F) = 1 :=
    projective_gauge_inverse F Fback c hc fleft
  have fscaled' : (c • F) * (c⁻¹ • Fback) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,fright,smul_smul,mul_inv_cancel₀ hc,one_smul]
  let s' := s.gauge (c • F) (c⁻¹ • Fback) fscaled fscaled'
  let t' := t.gauge G Gback gleft gright
  refine ⟨s',t',?_,?_⟩
  · exact s.projective_gauge_bridge t F Fback G Gback fleft fright gleft gright M N R Rback c hc pair inverse
  · rw [pair,inverse]
    have result := t.gauge_bridge s G Gback (c • F) (c⁻¹ • Fback)
      gleft gright fscaled fscaled' N M
    simpa only [Matrix.smul_mul,Matrix.mul_smul] using result

/-- The two explicit endpoint gauges work for any nonzero scalar used
to select the same invertible pair column. -/
theorem projective_gauge_bridge_pair_explicit {Q : Matrix X X K} (t : SlotLift Q A)
    (F Fback G Gback : Matrix A A K)
    (fleft : Fback * F = 1) (fright : F * Fback = 1)
    (gleft : Gback * G = 1) (gright : G * Gback = 1)
    (M N R Rback : Matrix A A K) (c : K) (hc : c ≠ 0)
    (baseInverse : N * M = 1) (pair : R = c • (F * M * Gback))
    (inverse : R * Rback = 1) :
    let source := s.gauge F Fback fleft fright
    let target := t.gauge G Gback gleft gright
    source.bridge target R Rback = s.bridge t M N ∧
      target.bridge source Rback R = t.bridge s N M := by
  have back : Rback = c⁻¹ • (G * N * Fback) :=
    projective_inverse_gauge F Fback M N Gback G R Rback c hc fleft gright baseInverse pair inverse
  have fscaled : (c⁻¹ • Fback) * (c • F) = 1 :=
    projective_gauge_inverse F Fback c hc fleft
  have fscaled' : (c • F) * (c⁻¹ • Fback) = 1 := by
    rw [Matrix.smul_mul,Matrix.mul_smul,fright,smul_smul,mul_inv_cancel₀ hc,one_smul]
  have unchanged := s.gauge_projective F Fback fleft fright c hc
  have forward := s.projective_gauge_bridge t F Fback G Gback fleft fright gleft gright
    M N R Rback c hc pair back
  have reverse := t.gauge_bridge s G Gback (c • F) (c⁻¹ • Fback)
    gleft gright fscaled fscaled' N M
  constructor
  · simpa only [SlotLift.bridge,unchanged.1,unchanged.2] using forward
  · rw [pair,back]
    simpa only [SlotLift.bridge,unchanged.1,unchanged.2,Matrix.smul_mul,Matrix.mul_smul] using reverse

end SlotLift

section FieldMap
variable {L : Type} [Field L] [Fintype X]

namespace SlotLift
/-- Extend every entry of a slot lift along the same field homomorphism. -/
def mapField (φ : K →+* L) {P : Matrix X X K} (s : SlotLift P A) :
    SlotLift (P.map φ) A where
  U := s.U.map φ
  V := s.V.map φ
  project := by rw [← Matrix.map_mul,s.project]
  inverse := by
    rw [← Matrix.map_mul,s.inverse]
    let _ : DecidableEq A := fun a b => Classical.propDecidable (a = b)
    rw [Matrix.map_one] <;> simp
end SlotLift

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
/-- Mapping a pair and then embedding it agrees with mapping the
whole computed bridge. -/
theorem map_between (φ : K →+* L) (M : Matrix A B K) (N : Matrix B A K) :
    (between M N).map φ = between (M.map φ) (N.map φ) := by
  ext a b
  simp [between,Matrix.map_apply,map_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem map_slot_bridge (φ : K →+* L) {P Q : Matrix X X K}
    (s : SlotLift P A) (t : SlotLift Q B) (M : Matrix A B K) (N : Matrix B A K) :
    (s.bridge t M N).map φ = s.U.map φ * between (M.map φ) (N.map φ) * t.V.map φ := by
  rw [SlotLift.bridge,Matrix.map_mul,Matrix.map_mul,map_between]
end FieldMap

end Holant.Oracle.Transfer
