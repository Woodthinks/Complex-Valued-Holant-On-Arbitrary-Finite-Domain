import Holant.ClassicalToralChart
import Holant.ClassicalSiteWeight
import Holant.ClassicalSiteColumn
import Holant.ChannelFlagPadding
import Holant.TorusSites

/-!
# Product actions of the occupied physical torus

The spectral tilt of each toral direction is available on the original
incidence, including its inactive complement. Its true support is the
sum of the selected sectors. The positive factorization theorem then
gives a single product action for every block.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Gauge Conditional Slot Change Assembly Mixing
open scoped MatrixOrder ComplexOrder Classical

namespace Slot.Toral

variable {K X : Type} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]
  {U : Matrix X K ℂ}

omit [DecidableEq X] in
theorem tilt_pos (U : Matrix X K ℂ) (p : K → ℝ) :
    (tilt U p).PosSemidef :=
  expand_pos U (show (Matrix.diagonal (fun x => (Real.exp (p x) : ℂ))).PosDef from
    Matrix.PosDef.diagonal (fun _ => Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩)).posSemidef

theorem tilt_support (hu : Uᴴ * U = 1) (p : K → ℝ) :
    SupportOf (tilt U p) (U * Uᴴ) := by
  have h : (Matrix.diagonal (fun x => (Real.exp (p x) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal (fun i => Complex.pos_iff.mpr ⟨Real.exp_pos _,rfl⟩)
  have eq : powerAt (tilt_pos U p) 0 = U * Uᴴ := by
    rw [powerAt_expand (tilt_pos U p) h.posSemidef hu rfl,powerAt_zero h,Channel.expand,Matrix.mul_one]
  rw [← eq]
  exact powerAt_support _

end Slot.Toral

namespace Sites

open Cook.Directed

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)
  {p : Σ v, I v} (W : N.Profile p) (j : W.J)

namespace Toral

theorem rotated_support (p : Σ v, I v) :
    N.rotated r.Q p * (N.rotated r.Q p)ᴴ = N.active p := by
  rw [rotated,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (r.Q p).val,
    rot_right,Matrix.mul_one,active]

theorem occupied : N.rotated r.Q p * (N.rotated r.Q p)ᴴ * W.L.V j = W.L.V j := by
  rw [r.rotated_support,← W.panel.total,← W.included j,← Matrix.mul_assoc,W.panel.sectors.sum_fix, W.included]

variable [DecidableEq D]

theorem positive_gate {z : N.Kept p → ℝ} (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    (N.position p).Allows S (Slot.Toral.tilt (N.rotated r.Q p) z) := by
  have h₁ : 1 ∈ N.returnSet p := returns.one (N.oriented p).gate
  have hm : ∀ X ∈ N.returnSet p, ∀ Y ∈ N.returnSet p, X * Y ∈ N.returnSet p :=
    fun _ hx _ hy => returns.mul (N.oriented p).iso hx hy
  have hg : realRotate (r.Q p) (Real.exp ∘ z) ∈ N.returnSet p := by
    apply returns.closed
    simpa only [one_mul,Function.comp_def,returnSet] using
      tilt_mem h₁ hm (U := r.Q p) (q := z) hz 1
  rw [Slot.Toral.tilt,rotated,← Channel.expand_comp]
  exact hg

theorem products (H : Physical S) :
    Slot.Toral.Products (N.rotated r.Q p) (W.L.V j) (toral (N.returnSet p) (r.Q p)) := by
  intro z hz
  have e := Slot.Toral.tilt_support (N.rotated_iso r.Q p) z
  rw [r.rotated_support,← W.panel.total] at e
  obtain ⟨a,A,ha,hp,b,u⟩ := Filtration.Positive.incidence W.L H
    (Slot.Toral.tilt_pos _ _) (r.positive_gate hz) W.panel.sectors W.panel.gate e
    (fun i => W.gates {i}) j
  refine ⟨a,A,hp,ha,?_⟩
  have v := u 1
  rw [powerAt_one] at v
  have w := congrArg (fun M => (W.L.V j)ᴴ * M) v
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,W.L.iso,one_mul,b] at w
  rw [v,← w]

theorem frames_at (H : Physical S) :
    ∃ F t, Slot.Toral.Fits (N.rotated r.Q p) (W.L.V j) F (toral (N.returnSet p) (r.Q p)) t :=
  (r.products W j H).fits (N.rotated_iso r.Q p) (W.L.iso j) (r.occupied W j)

end Toral
end Sites

end Holant.Pauli

