import Holant.MachineRouteBridgeGauge

/-! A local unit factor is independent of the chosen reference word up
to a scalar. Reciprocal route gauges remove that scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart.Transfer
open scoped Classical

variable {A K : Type} [Fintype A] [DecidableEq A] [CommRing K]

/-- Normalize one local factor at a chosen reference letter. -/
def normalizedLocalUnit (u : A → Kˣ) (reference : A) (x : A) : Kˣ :=
  u x * (u reference)⁻¹

omit [Fintype A] [DecidableEq A] in
theorem normalizedLocalUnit_change (u : A → Kˣ) (r s x : A) :
    normalizedLocalUnit u r x =
      (u s * (u r)⁻¹) * normalizedLocalUnit u s x := by
  simp [normalizedLocalUnit, mul_assoc, mul_left_comm]

omit [Fintype A] [DecidableEq A] in
theorem normalizedLocalUnit_map {L : Type} [CommRing L] (f : K →+* L)
    (u : A → Kˣ) (reference x : A) :
    Units.map f.toMonoidHom (normalizedLocalUnit u reference x) =
      normalizedLocalUnit (fun a => Units.map f.toMonoidHom (u a)) reference x := by
  simp [normalizedLocalUnit]

variable {F : Type} [Field F]

omit [Fintype A] in
/-- The same conclusion in field coordinates, including the reciprocal
needed for the dual slot. -/
theorem normalizedLocalUnit_diagonal_change (u : A → Fˣ) (r s : A) :
    let c : F := ((u s * (u r)⁻¹ : Fˣ) : F)
    Matrix.diagonal (fun x => ((normalizedLocalUnit u r x : Fˣ) : F)) =
      c • Matrix.diagonal (fun x => ((normalizedLocalUnit u s x : Fˣ) : F)) ∧
    Matrix.diagonal (fun x => (((normalizedLocalUnit u r x)⁻¹ : Fˣ) : F)) =
      c⁻¹ • Matrix.diagonal (fun x => (((normalizedLocalUnit u s x)⁻¹ : Fˣ) : F)) := by
  constructor
  · ext x y
    by_cases e : x = y
    · subst y
      simp [normalizedLocalUnit_change u r s x]
    · simp [e]
  · ext x y
    by_cases e : x = y
    · subst y
      simp [normalizedLocalUnit_change u r s x, mul_comm]
    · simp [e]

omit [Fintype A] in
/-- The induced matrix-space change is identical for all choices of
the reference letter. -/
theorem normalizedLocalUnit_between (u : A → Fˣ) (r s : A) :
    between
      (Matrix.diagonal (fun x => (((normalizedLocalUnit u r x)⁻¹ : Fˣ) : F)))
      (Matrix.diagonal (fun x => ((normalizedLocalUnit u r x : Fˣ) : F))) =
    between
      (Matrix.diagonal (fun x => (((normalizedLocalUnit u s x)⁻¹ : Fˣ) : F)))
      (Matrix.diagonal (fun x => ((normalizedLocalUnit u s x : Fˣ) : F))) := by
  let c : F := ((u s * (u r)⁻¹ : Fˣ) : F)
  have hc : c ≠ 0 := Units.ne_zero _
  obtain ⟨forward,backward⟩ := normalizedLocalUnit_diagonal_change u r s
  rw [forward,backward]
  exact between_projective_scale _ _ c hc

end Holant.Oracle.Transfer
