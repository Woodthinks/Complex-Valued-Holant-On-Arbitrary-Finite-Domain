import Holant.ClassicalRouteSlotReduction
import Holant.ClassicalRoutePhysicalReference
import Holant.ClassicalRouteProjective

/-! Pure and product returns selected by the complex schedule give
native models in the residue field whenever their normalized slot
coefficients are integral in the paired frames. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle.Transition Pauli.Slot.Toral
open scoped Classical ComplexOrder

variable {A K : Type} [Fintype A] [Field K] {v : Descent.Place K}

omit [Fintype A] in
theorem Along.one [DecidableEq A] : Along v (1 : Matrix A A ℂ) (1 : Matrix A A K) := by
  exact ⟨1,Matrix.map_one _ (map_zero v.A.subtype) (map_one v.A.subtype),
    Matrix.map_one _ (map_zero v.reduce) (map_one v.reduce)⟩

theorem Along.pure_of_normalized_adjoint [DecidableEq A] [Nonempty A]
    {M : Matrix A A ℂ} {M' N' : Matrix A A K} (h : Proportional M)
    (hm : Along v ((normFactor M)⁻¹ • M) M') (hn : Along v Mᴴ N') : Pure 1 1 M' N' := by
  have left : ((normFactor M)⁻¹ • M) * Mᴴ = 1 := by
    rw [Matrix.smul_mul,h.factor.2.1,smul_smul,inv_mul_cancel₀ h.factor.1.ne',one_smul]
  have right : Mᴴ * ((normFactor M)⁻¹ • M) = 1 := by
    rw [Matrix.mul_smul,h.factor.2.2,smul_smul,inv_mul_cancel₀ h.factor.1.ne',one_smul]
  have l := hm.mul hn
  have r := hn.mul hm
  rw [left] at l
  rw [right] at r
  exact ⟨l.functional Along.one,r.functional Along.one,Matrix.one_mul _,Matrix.one_mul _⟩

theorem Along.normalized_adjoint_of_det [DecidableEq A] [Nonempty A]
    {M : Matrix A A ℂ} {M' : Matrix A A K} (h : Proportional M)
    (hm : Along v ((normFactor M)⁻¹ • M) M') (live : M'.det ≠ 0) :
    ∃ N', Along v Mᴴ N' ∧ Pure 1 1 M' N' := by
  have left : ((normFactor M)⁻¹ • M) * Mᴴ = 1 := by
    rw [Matrix.smul_mul,h.factor.2.1,smul_smul,inv_mul_cancel₀ h.factor.1.ne',one_smul]
  obtain ⟨N',lift,right,left⟩ := hm.reciprocal_of_det left live
  exact ⟨N',lift,⟨right,left,Matrix.one_mul _,Matrix.one_mul _⟩⟩

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Slot.Hilbert Slot.Toral
open scoped Classical ComplexOrder

variable {α D V K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] {I : V → Type}
  [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] [Field K] {v : Descent.Place K}
  {N : Sites S I (fun _ => D)} {W : N.Selection} {x : W.Point}

abbrev SpectatorAt (x : W.Point) := Slot.rest ((W.item x.1).L.T x.2.1) x.2.2
abbrev spinChart (x : W.Point) : Matrix D (SpaceAt x × SpectatorAt x) ℂ :=
  (W.item x.1).L.position x.2.2 x.2.1

omit [DecidableEq D] in
theorem liftMap_native (M : Matrix (SpaceAt x) (SpaceAt x) ℂ) (h : Proportional M) :
    W.liftMap M = C (expand (lift (spinChart x)) (C ((normFactor M)⁻¹ • M) Mᴴ))
      (expand (lift (spinChart x)) (C Mᴴ ((normFactor M)⁻¹ • M))) := by
  have hn : normFactor Mᴴ = normFactor M := by
    apply factor_value
    rw [Matrix.conjTranspose_conjTranspose,h.factor.2.2]
  have ha : adjointAction Mᴴ = C Mᴴ ((normFactor M)⁻¹ • M) := by
    rw [adjointAction_as_conjugation,hn,Matrix.conjTranspose_conjTranspose]
    ext i j
    simp only [C,conjugation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [liftMap,embedded_loop_star h,embedded_loop,embedded_loop,adjointAction_as_conjugation M,ha]

variable {U : Matrix D (SpaceAt x × SpectatorAt x) K} {Q : Matrix (SpaceAt x × SpectatorAt x) D K}
  (hU : Along v (spinChart x) U) (hQ : Along v (spinChart x)ᴴ Q) (reciprocal : Q * U = 1)
  (spectatorUnit : (Fintype.card (SpectatorAt x) : K) ≠ 0) (spinUnit : (Fintype.card (SpaceAt x) : K) ≠ 0)
include hU hQ reciprocal spectatorUnit spinUnit

omit [DecidableEq D] in
theorem liftMap_residue_native {T : MapOn (D × D) K} {M : Matrix (SpaceAt x) (SpaceAt x) ℂ}
    (h : Proportional M) {M' N' : Matrix (SpaceAt x) (SpaceAt x) K}
    (hm : Along v ((normFactor M)⁻¹ • M) M') (hn : Along v Mᴴ N') (actual : Along v (W.liftMap M) T) :
    ∃ s : ClosedNativeReturn T, s.pureReturn ∧ (letI := s.spinFinite; s.M.trace ≠ 0 ↔ M'.trace ≠ 0) := by
  rw [liftMap_native M h] at actual
  have p : Support (1 : Matrix (SpaceAt x) (SpaceAt x) K) :=
    ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact spinUnit⟩
  exact hU.pure_slot_model hQ spectatorUnit reciprocal hm hn p (Along.pure_of_normalized_adjoint h hm hn) actual

omit [DecidableEq D] in
theorem reset_residue_native {T : MapOn (D × D) K} (actual : Along v (Z (W.pointSpace x) (W.pointSpace x)) T) :
    ∃ s : ClosedNativeReturn T, ¬s.pureReturn := by
  have e : W.pointSpace x = expand (lift (spinChart x)) (C (1 : Matrix (SpaceAt x) (SpaceAt x) ℂ) 1) := by
    change Slot.Hilbert.space (spinChart x) = _
    rw [Route.Coordinates.C_ident,Channel.expand,Matrix.mul_one,Slot.Hilbert.space]
  rw [e] at actual
  have p : Support (1 : Matrix (SpaceAt x) (SpaceAt x) K) :=
    ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact spinUnit⟩
  exact hU.reset_slot_model hQ spectatorUnit reciprocal Along.one p actual

omit [DecidableEq D] in
theorem ActualRow.closed_residue_native {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
    (hf : W.Flat f) {A : MapOn (D × D) ℂ} {T : MapOn (D × D) K}
    (h : W.ActualRow f x x A) (actual : Along v A T)
    (liftPure : ∀ {M}, W.Travel f x x M → ∃ M' N',
      Along v ((normFactor M)⁻¹ • M) M' ∧ Along v Mᴴ N') :
    Nonempty (ClosedNativeReturn T) := by
  rcases h with ⟨M,travel,rfl⟩|rfl
  · obtain ⟨M',N',hm,hn⟩ := liftPure travel
    obtain ⟨model,_⟩ := liftMap_residue_native hU hQ reciprocal spectatorUnit spinUnit
      (travel.proportional hf) hm hn actual
    exact ⟨model⟩
  · obtain ⟨model,_⟩ := reset_residue_native hU hQ reciprocal spectatorUnit spinUnit actual
    exact ⟨model⟩

end Holant.Pauli.Sites.Selection
