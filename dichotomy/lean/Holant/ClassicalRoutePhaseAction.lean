import Holant.ChannelFlagPhasedPassage

/-! A toral phase change acts on the actual coefficient of a pure
passage by its two slot filters, with the second filter transposed.
The remaining slots contribute only a single nonzero scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Conditional Slot Change
open Holant.Channel.Filtration.Local Holant.Pauli.Torus
open scoped Classical MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  (A : W.Diagonal r) (H : Pauli.Physical S)
  {v : V} (a : W.LabelsAt v) (w t : Directions (r.localDirections v))

def axisAngle (i : W.Positions v) := directionAt A a i (r.angles t i.1)

def axisPhase (i : W.Positions v) := angleGate (basisAt A a i) (axisAngle A a t i)

omit [DecidableEq D] in
theorem axisPhase_left (i : W.Positions v) : (axisPhase A a t i)ᴴ * axisPhase A a t i = 1 :=
  angleGate_left _ _

omit [DecidableEq D] in
theorem weightAt_phase (i : W.Positions v) (x : W.Row v a i) :
    weightAt A a w t i x =
      angleUnit (axisAngle A a t i x) * weightAt A a w 0 i x := by
  have h : r.angles (0 : Directions (r.localDirections v)) i.1 = 0 := rfl
  rw [weightAt,weightAt,h,map_zero]
  simp [axisAngle,Slot.Toral.weight,angleUnit]

include H in
theorem phase_formula :
    ∃ c : ℂ,c ≠ 0 ∧
      Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a =
        c • (kron (axisPhase A a t) *ᵥ Slot.Array.localKet (W.grids v) (r.expanded w) a) := by
  obtain ⟨c,hc,ht⟩ := adjusted_formula A a w t H
  obtain ⟨b,hb,h0⟩ := adjusted_formula A a w 0 H
  rw [phase_zero w] at h0
  let K := basisAt A a
  let d := fun i x => angleUnit (axisAngle A a t i x)
  let f := Slot.Array.localKet (W.grids v) (r.expanded w) a
  let g := Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a
  refine ⟨c / b,div_ne_zero hc hb,?_⟩
  have eq : Change.Torus.turn K g =
      (c / b) • (kron (fun i => Matrix.diagonal (d i)) *ᵥ Change.Torus.turn K f) := by
    rw [Filtration.Positive.kron_diagonal]
    funext x
    rw [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,ht x,h0 x]
    simp only [weightAt_phase A a w t,Finset.prod_mul_distrib]
    change c * ((∏ i, d i (x i)) * ∏ i, weightAt A a w 0 i (x i)) *
        Change.Torus.turn K (W.ketAt N.ket v a) x =
      (c / b) * ((∏ i, d i (x i)) * ((b * ∏ i, weightAt A a w 0 i (x i)) *
        Change.Torus.turn K (W.ketAt N.ket v a) x))
    field_simp [hb]
  have hK : kron (axisPhase A a t) = kron (fun i => (K i).val) *
      kron (fun i => Matrix.diagonal (d i)) * kron (fun i => (K i).valᴴ) := by
    rw [kron_mul,kron_mul]
    rfl
  rw [hK,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul]
  change g = kron (fun i => (K i).val) *ᵥ
    ((c / b) • (kron (fun i => Matrix.diagonal (d i)) *ᵥ Change.Torus.turn K f))
  rw [← eq,Change.Torus.back]

include H in
theorem paired_phase {c d : ℂ} (hc : c ≠ 0)
    {i j : W.Positions v}
    (P : Change.Paired (c • Slot.Array.localKet (W.grids v) (r.expanded w) a) i j)
    (Q : Change.Paired (d • Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a) i j)
    (hq : d • Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a ≠ 0) :
    ∃ b : ℂ,b ≠ 0 ∧ Q.W = b • (axisPhase A a t i * P.W * (axisPhase A a t j)ᵀ) := by
  obtain ⟨b,_,he⟩ := phase_formula A H a w t
  have eq : d • Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a =
      (d*b*c⁻¹) • (kron (axisPhase A a t) *ᵥ
        (c • Slot.Array.localKet (W.grids v) (r.expanded w) a)) := by
    rw [he,Matrix.mulVec_smul,smul_smul,smul_smul,mul_assoc _ c⁻¹,
      inv_mul_cancel₀ hc,mul_one]
  exact P.parallel Q (axisPhase A a t) hq eq

end Holant.Pauli.Sites.Selection
