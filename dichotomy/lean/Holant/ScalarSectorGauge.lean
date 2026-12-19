import Holant.ScalarBookBranches
import Holant.ScalarPairedDiagonal

/-! A single phase on a complete classical block has the same decoded
label at both physical ends. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan
open Matrix Finset Channel Cook.Directed Change Gauge
open Channel.Filtration.Physical Channel.Filtration.ReplayOp PhaseFlow
open Channel.Filtration.Controlled
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v,I v) ≃ C × Bool}
  (P : Plan pin A F) (a : ∀ c,W.J (headAt pin c) → ℝ)

def sectorAngle (c : C) (x : D) : ℝ :=
  if h : ∃ j,P.loc c j = x then a c h.choose.1 else 0

theorem sectorAngle_at (c : C) (x : (W.item (headAt pin c)).Index) :
    P.sectorAngle a c (P.loc c x) = a c x.1 := by
  have h : ∃ j,P.loc c j = P.loc c x := ⟨x,rfl⟩
  rw [sectorAngle,dite_eq_left h,(P.loc c).injective h.choose_spec]

theorem sectorAngle_columns (c : C) (j : W.J (headAt pin c)) :
    physicalColumns pin r (angleGauge (P.sectorAngle a) * P.u) (headAt pin c) *
      (W.item (headAt pin c)).L.V j =
      angleUnit (a c j) • (physicalColumns pin r P.u (headAt pin c) *
        (W.item (headAt pin c)).L.V j) := by
  have head (u : Many.Group C D) : matrixAtPort pin u (headAt pin c) = (u c).val := by
    rw [matrixAtPort,pin.apply_symm_apply]
    rfl
  have hinc : (angleDiagonal (P.sectorAngle a c)).val *
      inc ℂ (Channel.Filtration.ReplayOp.PartialGrid.slot (P.loc c) j) =
      angleUnit (a c j) • inc ℂ (Channel.Filtration.ReplayOp.PartialGrid.slot (P.loc c) j) := by
    ext x y
    change (Matrix.diagonal (fun x => angleUnit (P.sectorAngle a c x)) *
      inc ℂ (PartialGrid.slot (P.loc c) j)) x y = _
    rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases h : x = P.loc c ⟨j,y⟩
    · rw [h,P.sectorAngle_at]
    · have e : inc ℂ (Channel.Filtration.ReplayOp.PartialGrid.slot (P.loc c) j) x y = 0 := by
        change (if x = P.loc c ⟨j,y⟩ then (1 : ℂ) else 0) = 0
        exact ite_eq_right h
      rw [e,mul_zero,mul_zero]
  have h₀ : physicalColumns pin r (angleGauge (P.sectorAngle a) * P.u) (headAt pin c) =
      (angleDiagonal (P.sectorAngle a c)).val * physicalColumns pin r P.u (headAt pin c) := by
    simp only [physicalColumns,head,Pi.mul_apply,Units.val_mul,Matrix.mul_assoc,angleGauge]
  rw [h₀,Matrix.mul_assoc,P.reads,← Matrix.mul_assoc,hinc,Matrix.smul_mul]

namespace Viewed

variable {P} (B : P.Viewed) {f : Input ℂ D I}

theorem sectorAngle_word (v : V) (j : W.LabelsAt v) (x : Config (W.Row v j)) (i : I v) :
    P.sectorAngle a (pin ⟨v,i⟩).1 (B.word v j x i) = a _ ((B.rename ⟨v,i⟩).block (j i)) :=
  P.sectorAngle_at a _ _

theorem exponent_word (v : V) (j : W.LabelsAt v) (x y : Config (W.Row v j)) :
    angleExponent pin (P.sectorAngle a) v (B.word v j x) =
      angleExponent pin (P.sectorAngle a) v (B.word v j y) := by
  unfold angleExponent
  exact Finset.sum_congr rfl fun i _ => by simp only [B.sectorAngle_word a]

end Viewed
end Holant.Pauli.Sites.Selection.Plan
