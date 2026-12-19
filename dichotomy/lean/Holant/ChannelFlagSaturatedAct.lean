import Holant.ChannelFlagSaturatedShift
import Holant.EmpiricalValues

/-! A local phase stabilizer realizes the rotated ket up to a unit scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge Finset
open Holant.Pauli.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Local Channel.Saturation
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)


open Channel.Filtration.ReplayOp Change.Torus
variable [DecidableEq D] {v : V}

omit [DecidableEq D] in
theorem in_axes (f : Config (Local I N.Kept v) → ℂ) :
    kron (N.maps v) *ᵥ f = kron (fun j : I v => N.rotated r.Q ⟨v,j⟩) *ᵥ
      turn (System.localQ r.Q v) f := by
  change _ = kron (fun j => N.maps v j * (System.localQ r.Q v j).val) *ᵥ _
  rw [← kron_mul,← Matrix.mulVec_mulVec,back]

theorem pivot_shift (t w : Directions (r.localDirections v))
    (y : r.PhaseList) (d : ℝ)
    (h : ∀ x, turn (System.localQ r.Q v) (N.rescaled r.c v) x ≠ 0 →
        (∑ j,(y ⟨v,j⟩).val (x j)) = d + ∑ j,r.angles t j (x j)) :
    Spin.M (fun p => r.pivot p (y p)) v *ᵥ r.expanded w =
      angleUnit d • r.rotatedInput w t := by
  let T := fun j : I v => N.rotated r.Q ⟨v,j⟩
  let z := fun j : I v => angleUnit ∘ (y ⟨v,j⟩).val
  have hc : Spin.M (fun p => r.pivot p (y p)) v * kron T =
      kron T * Matrix.diagonal (fun x => ∏ j,z j (x j)) := by
    rw [← Channel.Filtration.Positive.kron_diagonal z,Spin.M,kron_mul,kron_mul]
    congr 1
    exact funext fun j => rotate_columns _ _ (N.rotated_iso r.Q ⟨v,j⟩)
  rw [expanded,rotatedInput,r.in_axes,r.in_axes (r.phased w t),Matrix.mulVec_mulVec,
    hc,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul]
  congr 1
  funext x
  rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul,r.read_phased,r.output_read]
  by_cases hx : turn (System.localQ r.Q v) (N.rescaled r.c v) x = 0
  · rw [hx,mul_zero,mul_zero,mul_zero,mul_zero]
  have ha := congrArg angleUnit (h x hx)
  simp only [angle_add,angle_sum] at ha
  change (∏ j,angleUnit ((y ⟨v,j⟩).val (x j))) * _ = _
  rw [ha,multiplier]
  simp only [angles]
  ac_rfl

theorem varying_shift (U : (Σ v,I v) → Op D) (t w : Directions (r.localDirections v))
    (i : I v) (z : r.PhaseList) :
    ∃ y, r.varying U y ⟨v,i⟩ = r.varying U z ⟨v,i⟩ ∧
      ∃ c : ℂ,star c * c = 1 ∧ Spin.M (r.varying U y) v *ᵥ r.expanded w =
        c • (Spin.M U v *ᵥ r.rotatedInput w t) := by
  obtain ⟨y,d,he,h⟩ := r.phase_shift i t (z ⟨v,i⟩)
  refine ⟨y,by rw [varying,varying,he],angleUnit d,angleUnit_star d,?_⟩
  have hm : Spin.M (r.varying U y) v =
      Spin.M U v * Spin.M (fun p => r.pivot p (y p)) v := by
    rw [Spin.M,Spin.M,Spin.M,kron_mul]
    rfl
  rw [hm,← Matrix.mulVec_mulVec,r.pivot_shift t w y d h,Matrix.mulVec_smul]

end Holant.Pauli.Sites.Toral
