import Holant.UniformCharacter

/-! Testing a tilted tensor separates its weight components. The
single-axis kernel has no cross terms between different total weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {p : I → D → D} {f : Data ℂ I D}

variable {V : I → Submodule ℝ (D → ℝ)}

def tint (p : I → D → D) (f : Data ℂ I D) (w : Directions V) : Data ℂ I D :=
  fun x => (Real.exp ((1/2) * ∑ i, (w i).val (p i (x i))) : ℂ) * f x

omit [Fintype D] in
theorem Determined.term (hf : Determined p f) (i : I) (Z : Matrix D D ℂ)
    {x y : I → D} (hx : f x ≠ 0) (hy : f y ≠ 0)
    (hz : kernel (axis i Z) x y ≠ 0) : labels p x = labels p y := by
  have he (j) (hj : j ≠ i) : p j (x j) = p j (y j) := by
    have ha : axis i Z j (x j) (y j) ≠ 0 :=
      fun h => hz (prod_eq_zero (mem_univ _) h)
    by_contra hn
    exact ha (by simp [axis,hj,mt (congrArg (p j)) hn])
  funext j
  by_cases hj : j = i
  · subst j; exact hf i x y hx hy he
  exact he j hj

theorem Determined.moment (hf : Determined p f) (i : I) (Z : Matrix D D ℂ)
    (w : Directions V) :
    pairing (action (axis i Z) (tint p f w)) (adj (tint p f w)) =
      ∑ t, (weightExp w t : ℂ) * pairing (action (axis i Z) (part p t f)) (adj (part p t f)) := by
  simp only [pairing,action,adj,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single_of_mem (labels p x) (mem_univ _)]
  · by_cases hx : f x = 0
    · simp [tint,part,hx]
    by_cases hy : f y = 0
    · simp [tint,part,hy]
    by_cases hz : kernel (axis i Z) x y = 0
    · simp [hz]
    have ht := hf.term i Z hx hy hz
    have el (a : ℝ) : (Real.exp a : ℂ) =
        (Real.exp ((1/2) * a) : ℂ) * (Real.exp ((1/2) * a) : ℂ) := by
      rw [← Complex.ofReal_mul,← Real.exp_add,show (1/2)*a+(1/2)*a = a by ring]
    change _ = star ((Real.exp ((1/2)*∑ j, (w j).val (labels p x j)) : ℂ) * f x) *
      (kernel (axis i Z) x y * ((Real.exp ((1/2)*∑ j, (w j).val (labels p y j)) : ℂ) * f y))
    simp only [part,ht,ite_true,weightExp,star_mul,Complex.star_def,Complex.conj_ofReal]
    rw [el]
    ring
  intro t _ hn
  simp [part,Ne.symm hn]

theorem Uniform.section_of_tints (hs : Distinct V) (hf : Determined p f)
    (hu : ∀ w : Directions V, Uniform p (tint p f w)) (t : I → D) :
    Uniform p (part p t f) := by
  intro i Z hz
  exact hs.compare (fun a => pairing (action (axis i Z) (part p a f)) (adj (part p a f)))
    (fun w => (hf.moment i Z w).symm.trans (hu w i Z hz)) t

theorem Uniform.rescale (hu : Uniform p f) (c : ℂ) : Uniform p (c • f) := by
  intro i Z hz
  have h := hu i Z hz
  rw [pairing] at h ⊢
  simp only [adj,Pi.smul_apply,smul_eq_mul,star_mul,action_smul]
  simp only [adj] at h
  calc
    _ = (c * star c) * ∑ x, star (f x) * action (axis i Z) f x := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [h,mul_zero]

end Holant.Channel.Filtration.Local
