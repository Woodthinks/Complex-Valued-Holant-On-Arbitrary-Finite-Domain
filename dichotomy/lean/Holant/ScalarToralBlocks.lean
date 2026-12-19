import Holant.ScalarUnitCorrection
import Holant.ChannelFlagBooksSpin

/-! A joint weight direction constant on a classical block acts by
its prescribed scalar there. Such a direction can therefore change
branch phases without changing the internal matrix lines. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Sites.Toral
open Matrix Channel Gauge Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral) {q : Σ v,I v} (W : N.Profile q)

def phaseOnActive (z : D → ℝ) : Matrix D D ℂ :=
  N.rotated r.Q q * Matrix.diagonal (fun i => angleUnit (z (r.a q i))) * (N.rotated r.Q q)ᴴ

omit [DecidableEq D] in
theorem compatible_action {z : D → ℝ} {a : W.J → ℝ}
    (h : r.compatible W z a) (j : W.J) :
    r.phaseOnActive (q := q) z * W.L.V j = angleUnit (a j) • W.L.V j := by
  let U := N.rotated r.Q q
  have he : Matrix.diagonal (fun i => angleUnit (z (r.a q i))) * (Uᴴ * W.L.V j) =
      angleUnit (a j) • (Uᴴ * W.L.V j) := by
    ext i t
    rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    by_cases hx : (Uᴴ * W.L.V j) i t = 0
    · rw [hx,mul_zero,mul_zero]
    · rw [h j i t hx]
  change U * Matrix.diagonal (fun i => angleUnit (z (r.a q i))) * Uᴴ * W.L.V j = _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,he,Matrix.mul_smul,← Matrix.mul_assoc]
  change angleUnit (a j) • (N.rotated r.Q q * (N.rotated r.Q q)ᴴ * W.L.V j) = _
  rw [Profile.active_rotated,← W.panel.total,Matrix.sum_mul,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [W.included]
  · intro l _ hl
    rw [← W.included j,← Matrix.mul_assoc,W.panel.sectors.orth _ _ hl,Matrix.zero_mul]

omit [DecidableEq D] in
theorem compatible_sector_action {z : D → ℝ} {a : W.J → ℝ}
    (h : r.compatible W z a) (j : W.J) :
    r.phaseOnActive (q := q) z * W.E j = angleUnit (a j) • W.E j := by
  rw [← W.L.supp,← Matrix.mul_assoc,r.compatible_action W h j,Matrix.smul_mul]

omit [DecidableEq D] in
theorem const_direction (c : ℝ) : (fun _ : D => c) ∈ r.directions q := by
  change (fun _ : D => c) ∘ r.a q ∈ toral (N.returnSet q) (r.Q q)
  exact const_toral ((r.L.spot q.1).one_mem q.2) ((r.L.spot q.1).mul q.2) (r.Q q) c

end Holant.Pauli.Sites.Toral
