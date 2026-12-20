import Holant.ScalarSectorGauge

/-! The phase of a playback gauge is constant on every actual sector,
so its coordinate inclusion is scaled by one common unit. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan
open Matrix Channel Cook.Directed Change Gauge
open Channel.Filtration.Physical Channel.Filtration.Controlled Channel.Filtration.ReplayOp
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  (P : Plan pin A F) (a : ∀ c,W.J (headAt pin c) → ℝ)

theorem sectorAngle_inclusion (c : C) (j : W.J (headAt pin c)) :
    (angleDiagonal (P.sectorAngle a c)).val *
      inc ℂ (PartialGrid.slot (P.loc c) j) =
      angleUnit (a c j) • inc ℂ (PartialGrid.slot (P.loc c) j) := by
  ext x y
  change (Matrix.diagonal (fun x => angleUnit (P.sectorAngle a c x)) *
    inc ℂ (PartialGrid.slot (P.loc c) j)) x y = _
  rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases h : x = P.loc c ⟨j,y⟩
  · rw [h,P.sectorAngle_at]
  · have zero : inc ℂ (PartialGrid.slot (P.loc c) j) x y = 0 := by
      change (if x = P.loc c ⟨j,y⟩ then (1 : ℂ) else 0) = 0
      exact ite_eq_right h
    rw [zero,mul_zero,mul_zero]

end Holant.Pauli.Sites.Selection.Plan
