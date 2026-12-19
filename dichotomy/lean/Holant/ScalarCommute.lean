import Holant.ClassicalToralSector
import Holant.UniformLabels

/-! The classical projections commute with every infinitesimal tilt.
Recovering this equality entry by entry uses injectivity of the real
exponential, without choosing a logarithm of a complex operator. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {p : Σ v, I v} (W : N.Profile p) [DecidableEq D]

private theorem commute_exp {K : Type} [Fintype K] [DecidableEq K]
    {T : Op K} {z : K → ℝ}
    (h : Commute T (Matrix.diagonal (fun i => (Real.exp (z i) : ℂ)))) :
    Commute T (Matrix.diagonal (fun i => (z i : ℂ))) := by
  unfold Commute SemiconjBy
  ext i j
  have b := congrArg (fun M : Op K => M i j) h.eq
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at b ⊢
  by_cases e : T i j = 0
  · rw [e,zero_mul,mul_zero]
  rw [mul_comm _ (T i j)] at b
  rw [Real.exp_injective (Complex.ofReal_injective (mul_left_cancel₀ e b)),mul_comm]

theorem scalar_commute (H : Physical S) (j : W.J) {z : N.Kept p → ℝ}
    (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    Commute (expand (N.inclusion p)ᴴ (W.E j)) (realRotate (r.Q p) z) := by
  let A := N.rotated r.Q p
  let P := W.E j
  let T := Slot.Toral.tilt A z
  let M := W.L.V j
  obtain ⟨c,B,_,_,ht⟩ := r.products W j H z hz
  have hx : P * (T * M) = T * M := by
    dsimp only [P,T,M,A]
    rw [ht,← Matrix.mul_assoc,W.included]
  have hp : P * T * P = T * P := by
    have e : P = M * Mᴴ := (W.L.supp j).symm
    calc
      P * T * P = P * (T * M) * Mᴴ := by rw [← Matrix.mul_assoc P T,Matrix.mul_assoc (P*T),← e]
      _ = T * P := by rw [hx,Matrix.mul_assoc,← e]
  have ha : Pᴴ = P := W.panel.sectors.adj j
  have hb : Tᴴ = T := (Slot.Toral.tilt_pos A z).isHermitian.eq
  have hu := congrArg Matrix.conjTranspose hp
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    ha,hb,← Matrix.mul_assoc,hp] at hu
  have hi : Aᴴ * A = 1 := N.rotated_iso r.Q p
  have hm := congrArg (fun R => Aᴴ * R * A) hu
  have hc : Commute (expand Aᴴ P) (Matrix.diagonal (fun i => (Real.exp (z i) : ℂ))) := by
    unfold Commute SemiconjBy
    dsimp only [T,Slot.Toral.tilt,Channel.expand] at hm ⊢
    simp only [Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,hi,Matrix.one_mul] at hm ⊢
    rw [Matrix.mul_assoc _ Aᴴ A,hi,Matrix.mul_one] at hm
    exact hm.symm
  have hd := congrArg (expand (r.Q p).val) (commute_exp hc).eq
  rw [← expand_mul (rot_left _),← expand_mul (rot_left _)] at hd
  have he : expand (r.Q p).val (expand Aᴴ P) = expand (N.inclusion p)ᴴ P := by
    dsimp only [A,rotated]
    rw [expand_comp,Matrix.conjTranspose_mul,← Matrix.mul_assoc,rot_right,Matrix.one_mul]
  rw [he] at hd
  exact hd

end Holant.Pauli.Sites.Toral
