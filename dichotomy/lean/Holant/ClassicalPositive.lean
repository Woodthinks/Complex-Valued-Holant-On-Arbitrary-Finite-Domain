import Holant.ClassicalDiagonal
import Holant.ClassicalPowers
import Holant.ClassicalReduction
import Holant.QuadraticPauli

/-!
# From matched diagonal tests to proportionality of rows

The ordinary matched test on the squared Gram table forces equality in
Cauchy–Schwarz whenever the inner product is nonzero. Applying the same
test to powers yields a bounded cross-ratio exponent. The zero-table case
is allowed, and a common live column is used only when extracting a power.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Channel

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The classical table can be normalized by one nonzero scalar whenever
it has a live entry. -/
def Tested (f : X → Y → ℝ) : Prop :=
  ∀ x y, f x y ≠ 0 → ∃ (R : Op (X × Y)) (c : ℂ), c ≠ 0 ∧ Matched R ∧ Diagonal R ∧
    ∀ p q, R (p,q) (p,q) = c * (f p q : ℂ)

namespace Tested

variable {f : X → Y → ℝ} (h : Tested f)

include h in
theorem minors {x x' : X} {y : Y} (hx : f x y ≠ 0) (hx' : f x' y ≠ 0) (z : Y) :
    f x y * f x' z = f x' y * f x z := by
  obtain ⟨R,c,hc,hm,hd,he⟩ := h x y hx
  have live (p : X) (hp : f p y ≠ 0) : R (p,y) (p,y) ≠ 0 := by
    rw [he]
    exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hp)
  have hh := matched_minors hm hd (live x hx) (live x' hx') z
  simp only [he] at hh
  rw [mul_mul_mul_comm c _ c,mul_mul_mul_comm c _ c] at hh
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  exact mul_left_cancel₀ (mul_ne_zero hc hc) hh

include h in
theorem rectangle {x x' : X} {y z : Y} (hx : f x y ≠ 0)
    (hx' : f x' y ≠ 0) (hz : f x z ≠ 0) : f x' z ≠ 0 := by
  intro h0
  exact mul_ne_zero hx' hz (by rw [← h.minors hx hx',h0,mul_zero])

theorem translated [AddCommGroup X] {g : X → ℝ} (hg : Tested (fun s t => g (s+t))) :
    Quadratic.BlockRankOne g :=
  fun _ _ _ hx hy z => hg.minors hx hy z

end Tested

namespace Gram

theorem conjugate (u v : Z → ℂ) : star (gram u v) = gram v u := by
  simp only [gram,star_sum,star_mul,star_star]

theorem self_eq (u : Z → ℂ) : gram u u = (∑ z, Complex.normSq (u z) : ℝ) := by
  simp only [gram,Complex.star_def,Complex.mul_conj,Complex.ofReal_sum]

theorem right_sub (u v w : Z → ℂ) (c : ℂ) :
    gram u (fun z => v z - c * w z) = gram u v - c * gram u w := by
  simp only [gram,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem left_sub (u v w : Z → ℂ) (c : ℂ) :
    gram (fun z => v z - c * w z) u = gram v u - star c * gram w u := by
  rw [← conjugate,right_sub,star_sub,star_mul',conjugate,conjugate]

theorem determinant (u v : Z → ℂ)
    (h : Complex.normSq (gram u u) * Complex.normSq (gram v v) =
      Complex.normSq (gram v u) * Complex.normSq (gram u v)) :
    gram u u * gram v v = gram v u * gram u v := by
  let x := ∑ z, Complex.normSq (u z)
  let y := ∑ z, Complex.normSq (v z)
  let z := Complex.normSq (gram u v)
  have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hc : gram v u * gram u v = (z : ℂ) := by
    rw [← conjugate,mul_comm,Complex.star_def,Complex.mul_conj]
  rw [← Complex.normSq_mul,← Complex.normSq_mul,hc,self_eq,self_eq,← Complex.ofReal_mul] at h
  have he : x*y = z := by
    apply (pow_left_inj₀ (mul_nonneg hx hy) (Complex.normSq_nonneg _) (by decide : 2 ≠ 0)).mp
    simpa only [Complex.normSq_ofReal,pow_two] using h
  rw [hc,self_eq,self_eq,← Complex.ofReal_mul]
  exact congrArg Complex.ofReal he

theorem proportional {u v : Z → ℂ} (hu : Live u) (hs : gram u v ≠ 0)
    (h : gram u u * gram v v = gram v u * gram u v) : Proportional u v := by
  have hn := gram_self_ne hu
  let c := gram u v / gram u u
  let w := fun z => v z - c * u z
  have hw : gram w w = 0 := by
    have hu' : gram u w = 0 := by
      unfold w c
      rw [right_sub,div_mul_cancel₀ _ hn,sub_self]
    have hv' : gram v w = 0 := by
      unfold w
      rw [right_sub,sub_eq_zero]
      unfold c
      rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm _ (gram u u),h,mul_comm]
    change gram (fun z => v z - c * u z) w = 0
    rw [left_sub,hu',hv',mul_zero,sub_self]
  exact ⟨c,div_ne_zero hs hn,fun i => sub_eq_zero.mp
    (Classical.byContradiction fun hi => gram_self_ne (u := w) ⟨i,hi⟩ hw)⟩

def Test (f : X → Z → ℂ) :=
  Tested (fun x y => Complex.normSq (gram (f x) (f y)))

theorem dichotomy {f : X → Z → ℂ} (h : Test f) (x y : X) :
    Proportional (f x) (f y) ∨ gram (f x) (f y) = 0 := by
  by_cases hs : gram (f x) (f y) = 0
  · exact Or.inr hs
  have hl : Live (f x) := by
    by_contra! hn
    unfold Live at hn
    push Not at hn
    exact hs (by simp [gram,hn])
  have hv : gram (f y) (f x) ≠ 0 := by rw [← conjugate]; exact star_ne_zero.mpr hs
  exact Or.inl (proportional hl hs (determinant _ _
    (Tested.minors h (Complex.normSq_eq_zero.not.mpr (gram_self_ne hl))
      (Complex.normSq_eq_zero.not.mpr hv) y)))

end Gram

/-- Power test applied to an entrywise table. -/
def Powered (f : X → Z → ℂ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ Fintype.card Z → Gram.Test (fun x z => f x z ^ n)

theorem powered_rows {f : X → Z → ℂ} (h : Powered f) {x y : X}
    (hc : ∃ z, f x z ≠ 0 ∧ f y z ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card Z ∧
      ∀ i j, (f x i * f y j)^n = (f y i * f x j)^n := by
  obtain ⟨z,hx,hy⟩ := hc
  obtain ⟨n,hn,hb,hs⟩ := power_sum_ne_zero (fun i => f y i * star (f x i))
    ⟨z,mul_ne_zero hy (star_ne_zero.mpr hx)⟩
  have hg : gram (fun i => f x i ^ n) (fun i => f y i ^ n) ≠ 0 := by
    simpa only [gram,mul_pow,star_pow] using hs
  have hp := (Gram.dichotomy (h n hn hb) x y).resolve_right hg
  refine ⟨n,hn,hb,?_⟩
  intro i j
  rw [mul_pow,mul_pow]
  exact (proportional_iff_minors ⟨z,pow_ne_zero n hx⟩ ⟨z,pow_ne_zero n hy⟩).mp hp i j

theorem tested_rectangle {f : X → Y → ℂ} (h : Tested (fun x y => Complex.normSq (f x y)))
    {x x' : X} {y y' : Y} (hx : f x y ≠ 0) (hx' : f x' y ≠ 0) (hy' : f x y' ≠ 0) :
    f x' y' ≠ 0 :=
  Complex.normSq_eq_zero.not.mp (h.rectangle
    (Complex.normSq_eq_zero.not.mpr hx) (Complex.normSq_eq_zero.not.mpr hx')
    (Complex.normSq_eq_zero.not.mpr hy'))

end Holant.ClassicalSum

