import Holant.SixTangent

/-! A bounded power of every unitary in a six-copy closed monoid
belongs to a diagonal one-parameter subgroup of the same monoid. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Gauge Channel.Corners Channel.Mixing Interpolation Matrix Finset
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {S : Set (Op I)}
    {U : Rot I} {p : I → ℂ} {x : I → ℝ}


theorem diagonal_power (n : ℕ) (U : Rot I) (p : I → ℂ) :
    rotateDiagonal U p ^ n = rotateDiagonal U (fun i => p i ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact (rotateDiagonal_one U).symm
  | succ n ih => rw [pow_succ,ih,rotateDiagonal_mul]; exact congrArg _ (funext fun i =>
      (pow_succ _ _).symm)

theorem Admits.period {n : ℕ} (h : Admits S) (hb : Bound I n)
    (hp : rotateDiagonal U p ∈ S) (hu : ∀ i, star (p i) * p i = 1) :
    ∃ y ∈ toral S U, (rotateDiagonal U p) ^ n = angleGate U y := by
  choose x hx using fun i => circle_surjective (hu i)
  have he : p = circle ∘ x := funext fun i => (hx i).symm
  subst p
  obtain ⟨v,hv⟩ := periods x
  obtain ⟨z,hz⟩ := hb.remove _ _ _ hv
  have ht := h.direction hp (fun _ => circle_ne _) hz
  refine ⟨_, (toral S U).smul_mem (2 * Real.pi) ht, ?_⟩
  rw [diagonal_power,angleGate]
  congr 1
  funext i
  have h0 : circle (z i) = 1 := (circle_eq_one _).mpr ⟨z i,rfl⟩
  simp only [Function.comp_apply,Pi.smul_apply,Pi.sub_apply]
  rw [smul_eq_mul,mul_comm,← circle,circle_sub,circle_pow,h0,star_one,mul_one]

end Holant.Six
