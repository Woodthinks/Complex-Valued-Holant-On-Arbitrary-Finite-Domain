import Holant.SingularValue
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

/-! A polynomial in the entries of finitely many complex matrices is
determined on independent unitary inputs. The proof first varies independent
phases and then clears the product of determinants. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Matrix Gauge MvPolynomial

def phase (r : ℝ) : ℂ := ((r : ℂ) + Complex.I) / ((r : ℂ) - Complex.I)

private theorem denom (r : ℝ) : (r : ℂ) - Complex.I ≠ 0 := by
  intro h
  have t := congrArg Complex.im h
  simp at t

theorem phase_inj : Function.Injective phase := by
  intro r s e
  have h := (div_eq_div_iff (denom r) (denom s)).mp e
  have t := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at t
  linarith

theorem phase_unit (r : ℝ) : phase r * star (phase r) = 1 := by
  have h : (r : ℂ) + Complex.I ≠ 0 := by
    intro e
    have t := congrArg Complex.im e
    simp at t
  simp only [phase, Complex.star_def, map_div₀, map_add, map_sub, Complex.conj_ofReal,
    Complex.conj_I, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero (denom r) h)]

variable {A D : Type}
abbrev Entry (A D : Type) := A × D × D
abbrev Functions (A D : Type) := MvPolynomial (Entry A D) ℂ

def entries (U : A → M D) : Entry A D → ℂ := fun i => U i.1 i.2.1 i.2.2

def generic (D : Type) (a : A) : Matrix D D (Functions A D) :=
  Matrix.of (fun x y => X (a,x,y))

variable [Fintype D] [DecidableEq D] [Fintype A]

theorem diagonal_unit (z : D → ℂ) (h : ∀ i, z i * star (z i) = 1) :
    diagonal z ∈ Matrix.unitaryGroup D ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose,diagonal_conjTranspose, diagonal_mul_diagonal]
  ext i j
  simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply, h]

set_option maxHeartbeats 500000 in
omit [Fintype A] in
theorem unitary_grid (p : Functions A D)
    (h : ∀ U : A → Rot D, eval (entries (fun a => (U a).val)) p = 0)
    (M₀ : A → M D) (hM : ∀ a, IsUnit (M₀ a)) : eval (entries M₀) p = 0 := by
  choose U V s _ hs using fun a => svd_matrix (M₀ a) (hM a)
  let f : Entry A D → MvPolynomial (A × D) ℂ := fun ⟨a,i,j⟩ =>
    ∑ k, C ((U a) i k) * X (a,k) * C ((V a) k j)
  let m (z : A × D → ℂ) (a : A) := (U a).val * (diagonal fun k => z (a,k)) * (V a).val
  have he (z : A × D → ℂ) :
      eval z (bind₁ f p) = eval (entries (m z)) p := by
    have hs₁ : eval z (bind₁ f p) = eval (fun i => eval z (f i)) p := aeval_bind₁ z f p
    rw [hs₁]
    suffices hh : (fun i => eval z (f i)) = entries (m z) by rw [hh]
    funext i
    rcases i with ⟨a,i,j⟩
    simp only [f, entries, m, eval_sum, map_mul, eval_X, eval_C, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hv : bind₁ f p = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range phase) (fun _ => Set.infinite_range_of_injective phase_inj)
    intro z hz
    rw [he, map_zero]
    have hu (a : A) : diagonal (fun k => z (a,k)) ∈ Matrix.unitaryGroup D ℂ := by
      refine diagonal_unit _ fun k => ?_
      obtain ⟨r,hr⟩ := hz (a,k) (Set.mem_univ _)
      rw [← hr, phase_unit]
    exact h (fun a => ⟨m z a,mul_mem (mul_mem (U a).property (hu a)) (V a).property⟩)
  have eq : M₀ = m (fun i => s i.1 i.2) := funext hs
  rw [eq, ← he (fun i => (s i.1 i.2 : ℂ)), hv, map_zero]

theorem unitary_dense (p : Functions A D)
    (h : ∀ U : A → Rot D, eval (entries (fun a => (U a).val)) p = 0) : p = 0 := by
  let q : Functions A D := ∏ a : A, (generic D a).det
  have e (M₀ : A → M D) : eval (entries M₀) q = ∏ a, (M₀ a).det := by
    simp only [q,eval_prod,RingHom.map_det]
    refine Finset.prod_congr rfl fun a _ => congrArg Matrix.det ?_
    ext i j
    exact eval_X (f := entries M₀) (a,i,j)
  have hn : q ≠ 0 := by
    intro eq
    have he := e (fun _ => 1)
    rw [eq,map_zero] at he
    simp at he
  suffices eq : q * p = 0 from (mul_eq_zero.mp eq).resolve_left hn
  apply MvPolynomial.funext
  intro z
  let M₀ : A → M D := fun a => Matrix.of fun i j => z (a,i,j)
  change eval (entries M₀) (q * p) = eval (entries M₀) 0
  rw [map_mul,e,map_zero]
  by_cases hm : ∀ a, IsUnit (M₀ a)
  · rw [unitary_grid p h M₀ hm,mul_zero]
  push Not at hm
  obtain ⟨a,ha⟩ := hm
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at ha
  rw [Finset.prod_eq_zero (Finset.mem_univ a) ha, zero_mul]

end Holant.Invariant
