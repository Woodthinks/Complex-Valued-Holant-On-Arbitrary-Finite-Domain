import Holant.BalanceRotation
import Holant.SingularValue
import Holant.Stationarity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Quantitative minimality of the paired moment equations.

In singular coordinates each entry changes by the exponential of a real
weight. Balance says that the mean weight vanishes. The bound below controls
the displacement in diagonal coordinates by the increase of squared norm. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open _root_.Holant.Directed

variable {D : Type}

abbrev Weights (D : Type) := Bool → D → ℝ

def exponent (r : Weights D) (x : Port → D) : ℝ :=
  ∑ a, (r a (x (a,false)) - r a (x (a,true)))

def dilate (r : Weights D) (T : Four D) (x : Port → D) : ℂ :=
  (Real.exp (exponent r x) : ℂ) * T x

theorem dilate_neg (r : Weights D) (T : Four D) : dilate (-r) (dilate r T) = T := by
  funext x
  have e : exponent (-r) x = -exponent r x := by
    simp only [exponent, Pi.neg_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold dilate
  rw [e, Real.exp_neg, Complex.ofReal_inv, inv_mul_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

variable [Fintype D]

theorem pair_mean (T : Four D) (h : Balanced T) (a : Bool) (i : D) :
    (∑ k, ∑ u, ∑ v, Complex.normSq (loop T a i k u v)) =
    (∑ k, ∑ u, ∑ v, Complex.normSq (loop T a k i u v)) := by
  have e := congrArg Complex.re (h a i i)
  simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using e

theorem mean_zero (T : Four D) (h : Balanced T) (r : Weights D) :
    (∑ x : Port → D, exponent r x * Complex.normSq (T x)) = 0 := by
  simp only [exponent, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← (loopArgs a).sum_comp]
  have he (i j u v : D) : loopArgs a (i,j,u,v) (a,false) = i ∧
      loopArgs a (i,j,u,v) (a,true) = j ∧
      T (loopArgs a (i,j,u,v)) = loop T a i j u v := by
    cases a <;> exact ⟨rfl,rfl,rfl⟩
  simp only [Fintype.sum_prod_type, (he _ _ _ _).1, (he _ _ _ _).2.1, (he _ _ _ _).2.2,
    sub_mul, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  conv_lhs => simp only [← Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (r a i * ·) (pair_mean T h a i)

private theorem bound_entry (w : ℝ) (z : ℂ) :
    Complex.normSq ((Real.exp w : ℂ) * z - z) + Complex.normSq z +
        2 * (w * Complex.normSq z) ≤ Complex.normSq ((Real.exp w : ℂ) * z) := by
  rw [← sub_one_mul, map_mul, map_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp w) (Complex.normSq_nonneg z)]

theorem displacement (T : Four D) (h : Balanced T) (r : Weights D) :
    energy (dilate r T - T) + energy T ≤ energy (dilate r T) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x (_ : x ∈ Finset.univ) =>
    bound_entry (exponent r x) (T x))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mean_zero T h, mul_zero, add_zero] at hsum
  exact hsum

theorem dilate_ge (T : Four D) (h : Balanced T) (r : Weights D) :
    energy T ≤ energy (dilate r T) :=
  (le_add_of_nonneg_left (energy_nonneg _)).trans (displacement T h r)

variable [DecidableEq D]

def radial (r : Weights D) (a : Bool) : Gauge D :=
  stretch (fun i => Real.exp (r a i)) (fun _ => Real.exp_pos _)

theorem radial_act (r : Weights D) (T : Four D) : act (radial r) T = dilate r T := by
  funext x
  let w : Port → ℝ := fun p => if p.2 then - r p.1 (x p) else r p.1 (x p)
  have hw : ∑ p, w p = exponent r x := by
    simp [w, exponent, Fintype.sum_prod_type, sub_eq_add_neg, add_comm]
  have hk (p : Port) (i : D) : kernel (radial r) p (x p) i =
      if x p = i then (Real.exp (w p) : ℂ) else 0 := by
    rcases p with ⟨a, _|_⟩ <;> simp [kernel, radial, stretch, w, Real.exp_neg]
  simp only [act,hk,Fintype.prod_ite_zero, ← funext_iff]
  simp [dilate, ← hw, Real.exp_sum,mul_comm]

theorem decompose (g : Bool → Gauge D) :
    ∃ (u v : Bool → Rot D) (r : Weights D), ∀ T,
      act g T = rotate u (dilate r (rotate v T)) := by
  choose u v s hs h using fun a => svd (g a)
  let r : Weights D := fun a i => Real.log (s a i)
  have he (a : Bool) : stretch (s a) (hs a) = radial r a := by
    apply direct_inj
    ext i j
    simp only [directM, Matrix.of_apply, stretch, radial, r, Real.exp_log (hs a i)]
  refine ⟨u,v,r,fun T => ?_⟩
  rw [← radial_act]
  unfold rotate
  simp only [act_compose]
  apply congrArg (fun z => act z T)
  exact funext fun a => (h a).trans (by rw [he])

theorem min_on_orbit {T : Four D} (h : Balanced T) (g : Bool → Gauge D) :
    energy T ≤ energy (act g T) := by
  obtain ⟨u,v,r,he⟩ := decompose g
  rw [he,rotate_energy]
  exact (rotate_energy T v).ge.trans (dilate_ge _ (rotate_balanced h v) _)

theorem min_on_closure {T : Four D} (h : Balanced T) :
    ∀ V ∈ closure (orbit T), energy T ≤ energy V := by
  apply closure_minimal (t := {V | energy T ≤ energy V}) _ (isClosed_le continuous_const energy_continuous)
  rintro _ ⟨g,rfl⟩
  exact min_on_orbit h g

theorem balanced_iff_minimal (T : Four D) : Balanced T ↔
    ∀ V ∈ closure (orbit T), energy T ≤ energy V :=
  ⟨min_on_closure, minimum_balanced (mem_closure T)⟩

end Holant.Gauge
