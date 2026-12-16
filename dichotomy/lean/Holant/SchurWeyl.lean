import Holant.SheetAction

/-! The invariant-theory calculation for any finite collection of wire
types. Simultaneous matrix powers have precisely the span of the separate
sheet permutations as their commutant. The statement is valid in every
dimension, including when the number of sheets exceeds the dimension. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant
open Matrix Gauge MvPolynomial
variable {A S D : Type} [Fintype A] [Fintype S]

def power (S : Type) [Fintype S] (U : A → M D) : M (Word A S D) :=
  Matrix.of fun x y => ∏ s, ∏ a, U a (x s a) (y s a)

def symbol (x y : Word A S D) : Functions A D := monomial (counts x y) 1

theorem eval_symbol (U : A → M D) (x y : Word A S D) :
    eval (entries U) (symbol x y) = power S U x y := by
  have hx (v : Entry A D) : (monomial (Finsupp.single v 1) (1 : ℂ)) = X v := rfl
  simp only [symbol,counts,monomial_sum_index,hx,map_one,one_mul,eval_prod,eval_X]
  rfl

variable [Fintype D] [DecidableEq A] [DecidableEq S] [DecidableEq D]

/-- Each invariant matrix is obtained by a single linear functional on the
entries of a generic tensor power. -/
theorem linear_specialization (B : M (Word A S D))
    (hB : ∀ g, B * sheet D g = sheet D g * B) :
    ∃ f : Functions A D →ₗ[ℂ] ℂ, ∀ x y, f (symbol x y) = B x y := by
  let all := Finset.univ.image (fun p : Word A S D × Word A S D => counts p.1 p.2)
  let b := Function.extend (fun p : Word A S D × Word A S D => counts p.1 p.2)
    (fun p => B p.1 p.2) (fun _ => 0)
  have hb (x y : Word A S D) : b (counts x y) = B x y := by
    unfold b Function.extend
    split
    · next h => exact count_determines B hB h.choose_spec
    · next e => exact (e ⟨(x,y),rfl⟩).elim
  refine ⟨∑ d ∈ all, b d • lcoeff ℂ d,fun x y => ?_⟩
  have ha : counts x y ∈ all := Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  change (∑ d ∈ all, b d * (monomial (counts x y) 1 : Functions A D).coeff d) = _
  simp [coeff_monomial,mul_ite,ha,hb]

theorem power_commutant (C₀ : M (Word A S D))
    (h : ∀ U : A → Rot D,
      power S (fun a => (U a).val) * C₀ = C₀ * power S (fun a => (U a).val)) :
    C₀ ∈ hull (sheet D (A := A) (S := S)) := by
  apply bicommutant _ sheet_one sheet_mul C₀
  intro B hB
  obtain ⟨f,hf⟩ := linear_specialization B hB
  ext x y
  let p : Functions A D := ∑ k, C₀ k y • symbol x k
  let q : Functions A D := ∑ k, C₀ x k • symbol k y
  have eq : p = q := by
    apply sub_eq_zero.mp
    apply unitary_dense
    intro U
    have he := congrArg (fun R : M (Word A S D) => R x y) (h U)
    rw [map_sub, sub_eq_zero]
    simp only [p,q,eval_sum,smul_eq_C_mul,map_mul,eval_C,eval_symbol]
    simpa only [Matrix.mul_apply,mul_comm] using he
  have he := congrArg f eq
  simpa only [p,q,map_sum,map_smul,smul_eq_mul,hf,Matrix.mul_apply,mul_comm] using he

omit [Fintype D] [DecidableEq A] [DecidableEq S] [DecidableEq D] in
theorem power_shuffle (U : A → M D) (g : A → Equiv.Perm S) (x y : Word A S D) :
    power S U (shuffle g x) (shuffle g y) = power S U x y := by
  simp only [power, Matrix.of_apply, shuffle]
  conv_lhs => rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun a _ =>
    Equiv.prod_comp (g a) (fun s => U a (x s a) (y s a))

theorem power_commutes_sheet (U : A → M D) (g : A → Equiv.Perm S) :
    power S U * sheet D g = sheet D g * power S U := by
  ext x y
  have he : shuffle g (shuffle g⁻¹ y) = y := by rw [← shuffle_mul,inv_mul_cancel,shuffle_one]
  conv_lhs => rw [← he,sheet_right]
  rw [sheet_left]
  exact (power_shuffle U g x (shuffle g⁻¹ y)).symm.trans (by rw [he])

theorem schur_weyl (C₀ : M (Word A S D)) :
    (∀ U : A → Rot D,
      power S (fun a => (U a).val) * C₀ = C₀ * power S (fun a => (U a).val)) ↔
    C₀ ∈ hull (sheet D (A := A) (S := S)) := by
  refine ⟨power_commutant C₀, fun h U => ?_⟩
  unfold hull at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact power_commutes_sheet _ _
  | zero => rw [mul_zero,zero_mul]
  | add _ _ _ _ e f => rw [mul_add,add_mul,e,f]
  | smul c _ _ e => rw [Matrix.mul_smul,Matrix.smul_mul,e]

end Holant.Invariant
