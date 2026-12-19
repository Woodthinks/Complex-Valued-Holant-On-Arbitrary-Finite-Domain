import Holant.WeightMoves

/-! Equality of all vertex masses and the two full edge marginals. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}
namespace Pattern
variable (P : Pattern C D I A)
variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)]
  {K : Type} [Field K] (L : C → Submodule ℚ (D → ℚ))

variable [∀ v, Fintype (A v)]
variable (p : (Σ v,A v) → ℝ)

def volume (v : W) := ∑ y : A v, p ⟨v,y⟩

theorem offset_value (a : W → ℚ) :
    p ⬝ᵥ lift (offset a) = (volume p) ⬝ᵥ lift a := by
  rw [dotProduct,Fintype.sum_sigma,dotProduct]
  refine sum_congr rfl fun v _ => ?_
  rw [volume,sum_mul]
  rfl

theorem delta_value (z : C → D → ℝ) :
    p ⬝ᵥ P.delta z =
    ∑ u : C × D, (mass (P.side false u) p - mass (P.side true u) p) * z u.1 u.2 := by
  rw [← P.adjust_eq,adjust_eval]

omit [Fintype C] [Fintype D] in
theorem volume_eq (h : balanced (extend (P.moves L)) p) (v w : W) :
    volume p v = volume p w := by
  let e : W → W → ℚ := fun v : W => Pi.single v (1 : ℚ)
  have he : ∑ i, (e v - e w) i = 0 := by simp [e,Pi.sub_apply,sum_sub_distrib]
  have g := h _ (lift_mem (P.pure_offset L (e v - e w) he))
  rw [offset_value] at g
  have hz : lift (e v - e w) = Pi.single v 1 - Pi.single w 1 := by
    ext i
    simp only [lift,e,Pi.sub_apply,Pi.single_apply]
    split_ifs <;> norm_num
  rw [hz,dotProduct_sub,dotProduct_single_one,dotProduct_single_one,sub_eq_zero] at g
  exact g

omit [Fintype C] [Fintype D] in
theorem volume_pos (h : balanced (extend (P.moves L)) p)
    (hp : 0 < ∑ x, p x) (v : W) : 0 < volume p v := by
  rw [Fintype.sum_sigma] at hp
  by_contra! e
  exact hp.not_ge (sum_nonpos fun w _ => (P.volume_eq L p h w v).le.trans e)

theorem initial_balance (hv : ∀ v, volume p v = 1)
    (hm : ∀ i, mass (P.side false i) p = mass (P.side true i) p) :
    balanced (extend (P.moves L)) p := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨t,⟨a,z,ha,_,rfl⟩,rfl⟩ := hb
    have e : lift (offset a + P.change ℚ z) =
        lift (offset a) + P.delta (fun c => lift (z c)) := by
      change _ = _ + P.change ℝ (fun c => lift (z c))
      rw [← P.change_lift]
      ext i
      simp [lift]
    rw [e,dotProduct_add,offset_value,P.delta_value]
    have tv : volume p = 1 := funext hv
    simp [tv,one_dotProduct,lift,← Rat.cast_sum,ha,hm]
  | zero => exact dotProduct_zero _
  | add u v _ _ hu hv => rw [dotProduct_add,hu,hv,zero_add]
  | smul a v _ hv => rw [dotProduct_smul,hv,smul_zero]

end Pattern
end Holant.Weight
