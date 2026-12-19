import Holant.ClassicalRoutePoweredSlot
import Holant.ClassicalRouteTransferLift
import Holant.MachineRouteTerminalModel

/-! The native terminal shape specializes with its rectangular slot
and its normalized spectator. The pure coefficient and its supported
inverse can be read in the two fibres of the same place. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Channel ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Slot.Hilbert
open scoped Classical

variable {X Y K : Type} [Field K] {v : Descent.Place K}
  {U : Matrix X Y ℂ} {V : Matrix Y X ℂ} {U' : Matrix X Y K} {V' : Matrix Y X K}

theorem Along.between_pair (hu : Along v U U') (hv : Along v V V') :
    Along v (between U V) (between U' V') := by
  obtain ⟨A,rfl,rfl⟩ := hu
  obtain ⟨B,rfl,rfl⟩ := hv
  let R : Matrix (X × X) (Y × Y) v.A := Matrix.of fun i j => A i.1 j.1 * B j.2 i.2
  refine ⟨R,?_,?_⟩ <;> ext i j <;> simp only [R,between,Matrix.map_apply,Matrix.of_apply,map_mul]

theorem Along.functional {M : Matrix X Y ℂ} {A B : Matrix X Y K} (h : Along v M A) (g : Along v M B) : A = B := by
  obtain ⟨P,hP,rfl⟩ := h
  obtain ⟨Q,hQ,rfl⟩ := g
  have eq : P = Q := Matrix.ext fun i j => Subtype.ext (congrFun (congrFun (hP.trans hQ.symm) i) j)
  rw [eq]

theorem Along.alongside_pair {A : MapOn X ℂ} {B : MapOn Y ℂ} {A' : MapOn X K} {B' : MapOn Y K}
    (hA : Along v A A') (hB : Along v B B') : Along v (alongside A B) (alongside A' B') := by
  obtain ⟨C,rfl,rfl⟩ := hA
  obtain ⟨D,rfl,rfl⟩ := hB
  let R : MapOn (X × Y) v.A := Matrix.of fun i j =>
    C (i.1.1,i.2.1) (j.1.1,j.2.1) * D (i.1.2,i.2.2) (j.1.2,j.2.2)
  refine ⟨R,?_,?_⟩ <;> ext i j <;> simp only [R,alongside,Matrix.map_apply,Matrix.of_apply,map_mul]

variable [Fintype Y]

theorem Along.reciprocal_of_det [DecidableEq Y] {A B : Matrix Y Y ℂ} {R : Matrix Y Y K}
    (hA : Along v A R) (hB : A * B = 1) (live : R.det ≠ 0) :
    ∃ S, Along v B S ∧ R * S = 1 ∧ S * R = 1 := by
  obtain ⟨P,rfl,rfl⟩ := hA
  let A := P.map v.A.subtype
  let R := P.map v.reduce
  have det : Scalar v A.det R.det := ⟨P.det,v.A.subtype.map_det _,v.reduce.map_det _⟩
  have adj : Along v A.adjugate R.adjugate := ⟨P.adjugate,v.A.subtype.map_adjugate _,v.reduce.map_adjugate _⟩
  have cert := adj.smul (det.inv live)
  have mul : (A.det⁻¹ • A.adjugate) * A = 1 := by
    rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ (det.source_ne live),one_smul]
  have e : A.det⁻¹ • A.adjugate = B := by
    calc
      _ = (A.det⁻¹ • A.adjugate) * (A * B) := by rw [hB,Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc,mul,Matrix.one_mul]
  rw [e] at cert
  refine ⟨R.det⁻¹ • R.adjugate,cert,?_,?_⟩
  · rw [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,inv_mul_cancel₀ live,one_smul]
  · rw [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,inv_mul_cancel₀ live,one_smul]

theorem Along.embedded (hu : Along v U U') (hv : Along v V V') {T : MapOn Y ℂ} {T' : MapOn Y K}
    (ht : Along v T T') : Along v (embeddedMap U V T) (embeddedMap U' V' T') :=
  ((hu.between_pair hv).mul ht).mul (hv.between_pair hu)

theorem Along.normalized [DecidableEq Y] (h : (Fintype.card Y : K) ≠ 0) :
    Along v (ClassicalSum.Cycle.normalized Y ℂ) (ClassicalSum.Cycle.normalized Y K) := by
  obtain ⟨c,hc,hρ⟩ := (Scalar.nat v (Fintype.card Y)).inv h
  let R : MapOn Y v.A := Matrix.of fun i j => if i.1 = i.2 ∧ j.1 = j.2 then c else 0
  refine ⟨R,?_,?_⟩
  · ext i j
    by_cases e : i.1 = i.2 ∧ j.1 = j.2
    · simpa [R,ClassicalSum.Cycle.normalized,e] using hc
    · simp [R,ClassicalSum.Cycle.normalized,e]
  · ext i j
    by_cases e : i.1 = i.2 ∧ j.1 = j.2 <;>
      simp [R,ClassicalSum.Cycle.normalized,e,hρ]

section Slot

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B]
  {E : Matrix X (A × B) ℂ} {E' : Matrix X (A × B) K} {F' : Matrix (A × B) X K}

theorem Along.slot_expand (hE : Along v E E') (hF : Along v Eᴴ F') (hB : (Fintype.card B : K) ≠ 0)
    {T : MapOn A ℂ} {T' : MapOn A K} (hT : Along v T T') :
    Along v (expand (lift E) T) (embeddedMap E' F' (alongside T' (ClassicalSum.Cycle.normalized B K))) := by
  rw [expand_lift_eq_embedded]
  exact hE.embedded hF (hT.alongside_pair (Along.normalized hB))

variable [Fintype X]

theorem Along.slot_expand_gauge [DecidableEq X] (g : Pauli.Route.Coordinates X ℂ)
    (hE : Along v (g.U * E) E') (hF : Along v (Eᴴ * g.V) F') (hB : (Fintype.card B : K) ≠ 0)
    {T : MapOn A ℂ} {T' : MapOn A K} (hT : Along v T T') :
    Along v (g.reframe g (expand (lift E) T))
      (embeddedMap E' F' (alongside T' (ClassicalSum.Cycle.normalized B K))) := by
  rw [expand_lift_eq_embedded,reframe_embedded]
  exact hE.embedded hF (hT.alongside_pair (Along.normalized hB))

omit [Fintype X] in
theorem Along.pure_slot_return (hE : Along v E E') (hF : Along v Eᴴ F') (hB : (Fintype.card B : K) ≠ 0)
    {M N : Matrix A A ℂ} {M' N' : Matrix A A K} (hM : Along v M M') (hN : Along v N N') :
    Along v (C (expand (lift E) (C M N)) (expand (lift E) (C N M)))
      (embeddedMap (between E' F') (between F' E')
        (C (alongside (C M' N') (ClassicalSum.Cycle.normalized B K))
          (alongside (C N' M') (ClassicalSum.Cycle.normalized B K)))) := by
  rw [← conjugation_embedded]
  exact (hE.slot_expand hF hB (hM.transfer_conjugation hN)).transfer_conjugation
    (hE.slot_expand hF hB (hN.transfer_conjugation hM))

theorem Along.reset_slot_return (hE : Along v E E') (hF : Along v Eᴴ F') (hB : (Fintype.card B : K) ≠ 0)
    (reciprocal : F' * E' = 1) {P Q : Matrix A A ℂ} {P' Q' : Matrix A A K}
    (hP : Along v P P') (hQ : Along v Q Q') (hq : Q'.trace ≠ 0) :
    Along v (Z (expand (lift E) (C P P)) (expand (lift E) (C Q Q)))
      (embeddedMap (between E' F') (between F' E')
        (Z (alongside (C P' P') (ClassicalSum.Cycle.normalized B K))
          (alongside (C Q' Q') (ClassicalSum.Cycle.normalized B K)))) := by
  rw [← reset_embedded E' F' reciprocal]
  apply (hE.slot_expand hF hB (hP.transfer_conjugation hP)).transfer_reset
    (hE.slot_expand hF hB (hQ.transfer_conjugation hQ))
  rw [embedded_trace E' F' reciprocal,trace_alongside,normalized_trace,mul_inv_cancel₀ hB,mul_one,Pauli.Route.trace_Y]
  exact pow_ne_zero 2 hq

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty B] in
private theorem slot_reciprocal_change (d₀ d₁ : DecidableEq (A × B))
    (h : letI := d₀; F' * E' = 1) : letI := d₁; F' * E' = 1 := by
  exact (Subsingleton.elim d₀ d₁) ▸ h

theorem Along.pure_slot_model (hE : Along v E E') (hF : Along v Eᴴ F') (hB : (Fintype.card B : K) ≠ 0)
    (reciprocal : F' * E' = 1) {M N : Matrix A A ℂ} {M' N' P : Matrix A A K}
    (hM : Along v M M') (hN : Along v N N') (p : Support P) (pure : Pure P P M' N')
    {T : MapOn (X × X) K} (actual : Along v (C (expand (lift E) (C M N)) (expand (lift E) (C N M))) T) :
    ∃ s : ClosedNativeReturn T, s.pureReturn ∧ (letI := s.spinFinite; s.M.trace ≠ 0 ↔ M'.trace ≠ 0) := by
  rw [actual.functional (hE.pure_slot_return hF hB hM hN)]
  exact ⟨ClosedNativeReturn.ofPure E' F'
    (slot_reciprocal_change inferInstance (@instDecidableEqProd A B (Classical.decEq A) inferInstance) reciprocal)
    hB p pure,trivial,Iff.rfl⟩

theorem Along.reset_slot_model (hE : Along v E E') (hF : Along v Eᴴ F') (hB : (Fintype.card B : K) ≠ 0)
    (reciprocal : F' * E' = 1) {P : Matrix A A ℂ} {P' : Matrix A A K}
    (hP : Along v P P') (p : Support P') {T : MapOn (X × X) K}
    (actual : Along v (Z (expand (lift E) (C P P)) (expand (lift E) (C P P))) T) :
    ∃ s : ClosedNativeReturn T, ¬s.pureReturn := by
  rw [actual.functional (hE.reset_slot_return hF hB reciprocal hP hP p.unit)]
  exact ⟨ClosedNativeReturn.ofReset E' F'
    (slot_reciprocal_change inferInstance (@instDecidableEqProd A B (Classical.decEq A) inferInstance) reciprocal)
    hB p,not_false⟩

theorem Along.gauged_pure_slot_model [DecidableEq X] (g : Pauli.Route.Coordinates X ℂ)
    (hE : Along v (g.U * E) E') (hF : Along v (Eᴴ * g.V) F') (hB : (Fintype.card B : K) ≠ 0)
    (reciprocal : F' * E' = 1) {M N : Matrix A A ℂ} {M' N' P : Matrix A A K}
    (hM : Along v M M') (hN : Along v N N') (p : Support P) (pure : Pure P P M' N')
    {T : MapOn (X × X) K}
    (actual : Along v (g.matrixLift.reframe g.matrixLift
      (C (expand (lift E) (C M N)) (expand (lift E) (C N M)))) T) :
    ∃ s : ClosedNativeReturn T, s.pureReturn ∧ (letI := s.spinFinite; s.M.trace ≠ 0 ↔ M'.trace ≠ 0) := by
  let F := expand (lift E) (C M N)
  let R := expand (lift E) (C N M)
  have eq : g.matrixLift.reframe g.matrixLift (C F R) = C (g.reframe g F) (g.reframe g R) := by
    rw [g.matrixLift.reframe_conjugation]
    simp only [Pauli.Route.Coordinates.reframe,Pauli.Route.Coordinates.matrixLift,
      Pauli.Route.Coordinates.direct,Pauli.Route.Coordinates.inverse,Matrix.mul_assoc]
  change Along v (g.matrixLift.reframe g.matrixLift (C F R)) T at actual
  rw [eq] at actual
  have read := (Along.slot_expand_gauge g hE hF hB (hM.transfer_conjugation hN)).transfer_conjugation
    (Along.slot_expand_gauge g hE hF hB (hN.transfer_conjugation hM))
  rw [conjugation_embedded] at read
  rw [actual.functional read]
  exact ⟨ClosedNativeReturn.ofPure E' F'
    (slot_reciprocal_change inferInstance (@instDecidableEqProd A B (Classical.decEq A) inferInstance) reciprocal)
    hB p pure,trivial,Iff.rfl⟩

theorem Along.gauged_reset_slot_model [DecidableEq X] (g : Pauli.Route.Coordinates X ℂ)
    (hE : Along v (g.U * E) E') (hF : Along v (Eᴴ * g.V) F') (hB : (Fintype.card B : K) ≠ 0)
    (reciprocal : F' * E' = 1) {P : Matrix A A ℂ} {P' : Matrix A A K} (hP : Along v P P') (p : Support P')
    {T : MapOn (X × X) K}
    (actual : Along v (g.matrixLift.reframe g.matrixLift (Z (expand (lift E) (C P P)) (expand (lift E) (C P P)))) T) :
    ∃ s : ClosedNativeReturn T, ¬s.pureReturn := by
  let F := expand (lift E) (C P P)
  let R := embeddedMap E' F' (alongside (C P' P') (ClassicalSum.Cycle.normalized B K))
  have eq : g.matrixLift.reframe g.matrixLift (Z F F) = Z (g.reframe g F) (g.reframe g F) :=
    g.matrixLift.reframe_reset g.matrixLift F F
  change Along v (g.matrixLift.reframe g.matrixLift (Z F F)) T at actual
  rw [eq] at actual
  have tr : R.trace ≠ 0 := by
    change (embeddedMap E' F' (alongside (C P' P') (ClassicalSum.Cycle.normalized B K))).trace ≠ 0
    rw [embedded_trace E' F' reciprocal,trace_alongside,normalized_trace,mul_inv_cancel₀ hB,mul_one,Pauli.Route.trace_Y]
    exact pow_ne_zero 2 p.unit
  have hF' : Along v (g.reframe g F) R := Along.slot_expand_gauge g hE hF hB (hP.transfer_conjugation hP)
  have red := hF'.transfer_reset hF' tr
  change Along v (Z (g.reframe g F) (g.reframe g F))
    (Z (embeddedMap E' F' (alongside (C P' P') (ClassicalSum.Cycle.normalized B K)))
       (embeddedMap E' F' (alongside (C P' P') (ClassicalSum.Cycle.normalized B K)))) at red
  rw [reset_embedded E' F' reciprocal] at red
  rw [actual.functional red]
  exact ⟨ClosedNativeReturn.ofReset E' F'
    (slot_reciprocal_change inferInstance (@instDecidableEqProd A B (Classical.decEq A) inferInstance) reciprocal)
    hB p,not_false⟩

end Slot
end Holant.Oracle.Chart.Transfer
