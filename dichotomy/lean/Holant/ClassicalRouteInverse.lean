import Holant.ClassicalRouteLoopForms
import Holant.ClassicalRouteProjectivePull

/-! Recurrence supplies a return path for every unregistered pure
prefix. A positive projective period upgrades this actual return path
to a projective inverse of the specified original prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Slot.Toral
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x y : W.Point} {T : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem Travel.return_path (h : W.Travel f x y T) (hr : W.Recurrent f) (hx : ¬W.hit f x) :
    ∃ M, W.Travel f y x M := by
  induction h with
  | refl => exact ⟨1,.refl _⟩
  | cons g _ ih =>
    obtain ⟨U,hU⟩ := hr _ _ hx _ g
    obtain ⟨V,hV⟩ := ih (mt g.hit.mpr hx)
    exact ⟨_,hV.append hU⟩

omit [DecidableEq D] in
theorem Travel.power_repeat {T : Channel.Op (SpaceAt x)} (h : W.Travel f x x T) (n : ℕ) :
    W.Travel f x x (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .refl _
  | succ n ih => rw [pow_succ]; exact ih.append h

omit [DecidableEq D] in
theorem Travel.projective_inverse (h : W.Travel f x y T) (hf : W.Flat f) (hr : W.Recurrent f)
    (hx : ¬W.hit f x) {e : ℕ} (he : 0 < e) (hp : W.Period f e) :
    ∃ U, W.Travel f y x U ∧ ∃ c : ℂ,c ≠ 0 ∧ U = c • Tᴴ := by
  obtain ⟨V,hV⟩ := h.return_path hr hx
  let hy := mt h.hit.mpr hx
  obtain ⟨c,hc⟩ := hp y hy _ (hV.append h)
  have hpow := ((hV.append h).power_repeat e).proportional hf
  have cn : c ≠ 0 := by
    intro h0
    rw [hc,h0,zero_smul] at hpow
    have eq := hpow.factor.2.1
    simp only [Matrix.conjTranspose_zero,Matrix.zero_mul] at eq
    exact hpow.factor.1.ne' ((smul_left_injective ℂ (one_ne_zero : (1 : Channel.Op (SpaceAt y)) ≠ 0))
      ((zero_smul ℂ (1 : Channel.Op (SpaceAt y))).trans eq)).symm
  let U := (V*T)^(e-1)*V
  have hU : W.Travel f y x U := ((hV.append h).power_repeat (e-1)).append hV
  have hUT : U*T = c • 1 := by
    change (V*T)^(e-1)*V*T = _
    rw [Matrix.mul_assoc,← pow_succ,Nat.sub_add_cancel he,hc]
  have hT := h.proportional hf
  refine ⟨U,hU,(normFactor T)⁻¹*c,mul_ne_zero (inv_ne_zero hT.factor.1.ne') cn,?_⟩
  have eq := congrArg (fun L : Channel.Op (SpaceAt y) => L*Tᴴ) hUT
  rw [Matrix.mul_assoc,hT.factor.2.1,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at eq
  rw [← smul_smul,← eq,inv_smul_smul₀ hT.factor.1.ne']

end Holant.Pauli.Sites.Selection
