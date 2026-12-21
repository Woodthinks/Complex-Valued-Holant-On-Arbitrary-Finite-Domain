import Holant.Rotation
import Holant.Minimum

/-! The two moment equations are invariant under the compact subgroup.
One loop is conjugated in matrix slices. Summing over it is an invariant
Hilbert--Schmidt pairing, which handles the other loop. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Matrix
open _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D]

def slice (T : Four D) (a : Bool) (u v : D) : M D := Matrix.of fun i j => loop T a i j u v

def upper (T : Four D) (a : Bool) : M D :=
  ∑ u, ∑ v, slice T a u v * star (slice T a u v)

def lower (T : Four D) (a : Bool) : M D :=
  ∑ u, ∑ v, star (slice T a u v) * slice T a u v

omit [DecidableEq D] in
theorem upper_apply (T : Four D) (a : Bool) (i j : D) :
    upper T a i j = ∑ k, ∑ u, ∑ v, loop T a i k u v * star (loop T a j k u v) := by
  simp only [upper, Matrix.sum_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, slice, Matrix.of_apply]
  rw [Finset.sum_comm (f := fun k u =>
    ∑ v, loop T a i k u v * star (loop T a j k u v))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [DecidableEq D] in
theorem lower_apply (T : Four D) (a : Bool) (i j : D) :
    lower T a i j = ∑ k, ∑ u, ∑ v, loop T a k j u v * star (loop T a k i u v) := by
  simp only [lower, Matrix.sum_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, slice, Matrix.of_apply]
  rw [Finset.sum_comm (f := fun k u =>
    ∑ v, loop T a k j u v * star (loop T a k i u v))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq D] in
theorem balanced_iff (T : Four D) : Balanced T ↔ ∀ a, upper T a = lower T a := by
  constructor
  · intro h a
    ext i j
    rw [upper_apply,lower_apply,h a]
  · intro h a i j
    rw [← upper_apply, ← lower_apply, h]

def turn (T : Four D) (a : Bool) (U : Rot D) : Four D :=
  act (alongLoop a (unit U)) T

theorem slice_turn (T : Four D) (a : Bool) (U : Rot D) (u v : D) :
    slice (turn T a U) a u v = U.val * slice T a u v * star U.val := by
  ext i j
  have he : slice (turn T a U) a u v i j =
      ∑ r, U i r * ∑ s, star (U j s) * slice T a u v r s := by
    cases a <;> exact act_along_loop _ _ _ _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem conjugate_product (U : Rot D) (A B : M D) :
    U.val * A * star U.val * star (U.val * B * star U.val) =
    U.val * (A * star B) * star U.val := by
  rw [star_mul,star_mul,star_star]
  have h : star U.val * U.val = 1 := U.property.1
  simp only [mul_assoc, ← mul_assoc (star U.val) U.val, h, one_mul]

theorem adjoint_conjugate (U : Rot D) (B : M D) :
    star (U.val * B * star U.val) = U.val * star B * star U.val := by
  rw [star_mul,star_mul,star_star,mul_assoc]

theorem upper_turn (T : Four D) (a : Bool) (U : Rot D) :
    upper (turn T a U) a = U.val * upper T a * star U.val := by
  simp only [upper, slice_turn, conjugate_product, Finset.mul_sum, Finset.sum_mul]

theorem lower_turn (T : Four D) (a : Bool) (U : Rot D) :
    lower (turn T a U) a = U.val * lower T a * star U.val := by
  have he (A : M D) :
      star (U.val * A * star U.val) * (U.val * A * star U.val) =
        U.val * (star A * A) * star U.val := by
    simpa only [adjoint_conjugate, star_star] using conjugate_product U (star A) (star A)
  simp only [lower, slice_turn, he, Finset.mul_sum, Finset.sum_mul]

theorem pairing_turn (U : Rot D) (A B : M D) :
    (U.val * A * star U.val * star (U.val * B * star U.val)).trace =
      (A * star B).trace := by
  rw [conjugate_product, Matrix.trace_mul_comm, ← mul_assoc, U.property.1, one_mul]

theorem loop_pairing (T : Four D) (a : Bool) (U : Rot D) (i j k l : D) :
    (∑ u, ∑ v, loop (turn T a U) (!a) i j u v * star (loop (turn T a U) (!a) k l u v)) =
      ∑ u, ∑ v, loop T (!a) i j u v * star (loop T (!a) k l u v) := by
  have e (S : Four D) (r s u v : D) :
      loop S (!a) r s u v = slice S a r s u v := by cases a <;> rfl
  have eq := pairing_turn U (slice T a i j) (slice T a k l)
  rw [← slice_turn, ← slice_turn] at eq
  simpa only [e, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using eq

theorem turn_balanced {T : Four D} (h : Balanced T) (a : Bool) (U : Rot D) :
    Balanced (turn T a U) := by
  intro b i j
  by_cases hb : b = a
  · subst b
    rw [← upper_apply, ← lower_apply, upper_turn, lower_turn, (balanced_iff T).mp h]
  · have e : b = !a := by cases a <;> cases b <;> simp_all
    rw [e]
    simp only [loop_pairing]
    exact h _ _ _

theorem turn_energy (T : Four D) (a : Bool) (U : Rot D) :
    energy (turn T a U) = energy T := by
  rw [energy_loop _ (!a), energy_loop T (!a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg Complex.re (loop_pairing T a U i j i j)
  simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using h

theorem two_turns (T : Four D) (u : Bool → Rot D) :
    rotate u T = turn (turn T false (u false)) true (u true) := by
  unfold turn rotate
  rw [act_compose]
  refine congrArg (fun g => act g T) ?_
  funext a
  cases a <;> simp [alongLoop]

theorem rotate_balanced {T : Four D} (h : Balanced T) (u : Bool → Rot D) :
    Balanced (rotate u T) := by
  rw [two_turns]
  exact turn_balanced (turn_balanced h _ _) _ _

theorem rotate_energy (T : Four D) (u : Bool → Rot D) :
    energy (rotate u T) = energy T := by
  rw [two_turns, turn_energy, turn_energy]

theorem rotate_continuous : Continuous (fun p : (Bool → Rot D) × Four D => rotate p.1 p.2) := by
  apply continuous_pi
  intro x
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul ((continuous_apply y).comp continuous_snd)
  apply continuous_finsetProd
  rintro ⟨a,b⟩ _
  have h : Continuous (fun p : (Bool → Rot D) × Four D => (p.1 a).val (x (a,b)) (y (a,b))) :=
    (continuous_subtype_val.comp ((continuous_apply a).comp continuous_fst)).matrix_elem _ _
  cases b
  · exact h
  · exact h.star

end Holant.Gauge
