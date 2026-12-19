import Holant.ChannelFlagUnitReduction

/-!
# Good reduction of the rigid factor

The only nonvanishing requirement for all matrix-unit identities is
the survival of the full pairing. It implies the single-site trace
coefficients are nonzero by evaluating at the identity.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Channel.Filtration.Rigid
open Matrix Finset Controlled UnitTest
open scoped Classical
variable {O L K I : Type} [CommRing O] [Field L] [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]

omit [∀ i,Fintype (X i)] in
theorem axis_one (i : I) :
    Axes.axis i (1 : Matrix (X i) (X i) K) = 1 := by
  ext x y
  by_cases h : ∀ j,j ≠ i → x j = y j
  · rw [Axes.axis_at _ _ _ _ h,Matrix.one_apply,Matrix.one_apply]
    have e : x i = y i ↔ x = y :=
      ⟨fun hi => funext fun j => by by_cases hh : j = i; subst j; exact hi; exact h j hh,
        fun h => congrFun h i⟩
    simp only [e]
  rw [Axes.axis_away _ _ _ _ h,Matrix.one_apply_ne]
  rintro rfl
  exact h (fun _ _ => rfl)

theorem Uniform.reduce (φ : O →+* L) (hφ : Function.Injective φ) (ρ : O →+* K)
    (f d : Word X → O) (h : Uniform (φ ∘ f) (φ ∘ d))
    (hm : ρ (d ⬝ᵥ f) ≠ 0) : Uniform (ρ ∘ f) (ρ ∘ d) := by
  rw [dot] at hm
  obtain ⟨w,_,_⟩ := exists_ne_zero_of_sum_ne_zero hm
  refine ⟨hm,fun i => ?_,fun i j hij => ?_⟩
  · have ht := from_units i (UnitTest.one φ hφ ρ f d h i (w i))
    refine ⟨_,?_,ht⟩
    intro hz
    have he := ht 1
    rw [axis_one,Matrix.one_mulVec,hz,zero_mul] at he
    exact hm he
  exact ⟨_,from_double i j (UnitTest.pair φ hφ ρ f d h i j hij (w i) (w j))⟩

theorem Uniform.scale {f d : Word X → K} (h : Uniform f d)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : Uniform (a • f) (b • d) := by
  refine ⟨?_,fun i => ?_,fun i j hij => ?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_ne_zero hb (mul_ne_zero ha h.mass)
  · obtain ⟨c,hn,hc⟩ := h.single i
    refine ⟨b * a * c,mul_ne_zero (mul_ne_zero hb ha) hn,fun M => ?_⟩
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,hc,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨c,hc⟩ := h.pair i j hij
  refine ⟨b * a * c,fun M N => ?_⟩
  rw [Matrix.mulVec_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,hc,
    smul_eq_mul,smul_eq_mul]
  ring

end Holant.Channel.Filtration.Rigid
