import Holant.ScalarCoverProbeRestriction

/-! Transport the numerical test in a single frame. Its projection is
an ordinary coordinate inclusion in those coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 340000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Channel.Filtration.Controlled Oracle.Chart.Transfer Descent
open scoped Classical

variable {K L D A : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] (e : A ↪ D)

omit [DecidableEq A] in
theorem ProbeRay.filtered (φ : K →+* L) (B : BasisMap D D L)
    (P T : Matrix D D K) (x : D → K) (M : Matrix D D L)
    (f : D → L) (a b : L) (ha : a ≠ 0) (hb : b ≠ 0)
    (readP : P.map φ = B.push (inc L e * (inc L e)ᵀ))
    (readT : T.map φ = b • B.push M)
    (letter : φ ∘ x = a • (B.u *ᵥ f)) :
    let z := (inc L e * (inc L e)ᵀ) *ᵥ f
    ProbeRay (P *ᵥ x) (T *ᵥ (P *ᵥ x)) ↔ ProbeRay z (M *ᵥ z) := by
  dsimp only
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  apply ProbeRay.transported φ B _ _ _ _ _ _ a b ha hb readP _ letter
  rw [Matrix.map_mul,readT,readP,Matrix.smul_mul,BasisMap.push_mul]

omit [DecidableEq A] in
theorem ProbeRay.empty_word (M : Matrix D D L) (f : D → L) (zero : f ∘ e = 0) :
    let z := (inc L e * (inc L e)ᵀ) *ᵥ f
    ¬ ProbeRay z (M *ᵥ z) := by
  dsimp only
  intro live
  apply live.1
  have pull : (inc L e)ᵀ *ᵥ f = f ∘ e := by
    ext i
    simp [inc,Matrix.mulVec,dotProduct]
  rw [← Matrix.mulVec_mulVec,pull,zero,Matrix.mulVec_zero]

variable (ν : Place L)

theorem probe_on_chart (S R : Matrix D D ν.A) (T : Channel.Op A) (c : ℂˣ)
    (H M : Channel.Op D) (C : Matrix D A ℂ) (phase : ℂ)
    (normal : star phase * phase = 1) (frame : H * C = phase • inc ℂ e)
    (forward : S.map ν.A.subtype = c.val • (H * M * Hᴴ))
    (back : R.map ν.A.subtype = c.inv • (H * Mᴴ * Hᴴ))
    (sector : M = C * T * Cᴴ) (iso : Tᴴ * T = 1)
    (f : D → L) :
    let z := (inc L e * (inc L e)ᵀ) *ᵥ f
    let U := S.submatrix e e
    (R.submatrix e e) * U = 1 ∧ U.map ν.A.subtype = c.val • T ∧
      (ProbeRay z (S.map ν.reduce *ᵥ z) ↔ ProbeRay (f ∘ e) (U.map ν.reduce *ᵥ (f ∘ e))) := by
  rw [sector,probe_gauge e H C T phase normal frame] at forward
  rw [sector,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc C,probe_gauge e H C Tᴴ phase normal frame] at back
  obtain ⟨undo,up⟩ := probe_reciprocal ν e S R T c iso forward back
  rw [← Matrix.smul_mul,← Matrix.mul_smul] at forward
  exact ⟨undo,up,probe_restriction ν e S _ forward f⟩

end Holant.Oracle.Chart.Weyl
