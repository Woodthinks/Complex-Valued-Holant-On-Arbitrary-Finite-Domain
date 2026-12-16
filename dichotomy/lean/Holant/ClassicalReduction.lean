import Holant.ClassicalElimination
import Holant.ClassicalSupports
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Ring.GeomSum

/-!
# Survival of row directions under reduction

The argument separates three facts. A cross-ratio power cannot first
become trivial modulo a characteristic prime to its exponent. Orthogonality
of the deformed rows passes to the surviving entries by continuity. A
family of pairwise orthogonal representatives has size at most the number
of columns. Together they give the palette and direction test used in
the classical elimination algorithm.
-/

set_option autoImplicit false

noncomputable section

namespace Holant.ClassicalSum

open Transitions
open scoped Classical

variable {A K Z X : Type} [CommRing A] [IsDomain A] [Field K]

/-- If two units have equal n-th powers and equal reductions, the geometric
sum is still a unit. Cancellation takes place before reduction. -/
theorem lift_power_equality (ρ : A →+* K) {x y : A} {n : ℕ}
    (hn : (n : K) ≠ 0) (hx : ρ x ≠ 0) (h : ρ x = ρ y) (hp : x^n = y^n) : x = y := by
  let s := ∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)
  have hs : ρ s ≠ 0 := by
    unfold s
    rw [map_sum]
    simp only [map_mul,map_pow,← h]
    rw [geom_sum₂_self]
    exact mul_ne_zero hn (pow_ne_zero _ hx)
  have hnz : s ≠ 0 := fun he => hs (by rw [he,map_zero])
  have hprod : s * (x-y) = 0 := by rw [show s * (x-y) = _ from geom_sum₂_mul x y n,hp,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hnz)

/-- The exact version for a positive exponent at most the row width. -/
theorem lift_small_power (ρ : A →+* K) {p : ℕ} [CharP K p] {x y : A} {n : ℕ}
    (hpos : 0 < n) (hsmall : n < p)
    (hx : ρ x ≠ 0) (h : ρ x = ρ y) (hp : x^n = y^n) : x = y :=
  lift_power_equality ρ (fun e =>
    hsmall.not_ge (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff K p n).mp e))) hx h hp

section Gram

variable [Fintype Z]

/-- Linear in the second row. -/
def gram (u v : Z → ℂ) := ∑ i, v i * star (u i)

theorem gram_self_ne {u : Z → ℂ} (hu : Live u) : gram u u ≠ 0 := by
  obtain ⟨i,hi⟩ := hu
  have hp : 0 < ∑ z, Complex.normSq (u z) := Finset.sum_pos'
    (fun _ _ => Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩
  unfold gram
  simp only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

theorem gram_ne_of_proportional {u v : Z → ℂ} (hu : Live u) (h : Proportional u v) :
    gram u v ≠ 0 := by
  obtain ⟨c,hc,he⟩ := h
  have hsum : gram u v = c * gram u u := by
    unfold gram
    simp only [he,mul_assoc,Finset.mul_sum]
  rw [hsum]
  exact mul_ne_zero hc (gram_self_ne hu)

theorem independent_of_gram [Fintype X] (V : X → Z → ℂ) (hl : ∀ x, Live (V x))
    (ho : ∀ x y, x ≠ y → gram (V x) (V y) = 0) :
    LinearIndependent ℂ V := by
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have h : (∑ y, c y * gram (V x) (V y)) = 0 := by
    unfold gram
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z _
    rw [← Finset.sum_mul]
    have hz : ∑ y, c y * V y z = 0 := by
      simpa [Finset.sum_apply] using congrFun hc z
    rw [hz,zero_mul]
  rw [Fintype.sum_eq_single x (fun y hy => by rw [ho x y (Ne.symm hy),mul_zero])] at h
  exact (mul_eq_zero.mp h).resolve_right (gram_self_ne (hl x))

theorem orthogonal_card [Fintype X] (V : X → Z → ℂ) (hl : ∀ x, Live (V x))
    (ho : ∀ x y, x ≠ y → gram (V x) (V y) = 0) :
    Fintype.card X ≤ Fintype.card Z :=
  (independent_of_gram V hl ho).fintype_card_le_finrank.trans_eq (Module.finrank_pi ℂ)

end Gram

section Specialization

variable (ρ : A →+* K) (φ : A →+* ℂ)

def surviving (u : Z → A) (i : Z) : ℂ := if ρ (u i) = 0 then 0 else φ (u i)

omit [IsDomain A] in
theorem lift_live (hφ : Function.Injective φ) {u : Z → A} (hu : Live (ρ ∘ u)) :
    Live (φ ∘ u) := by
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,fun h => hi (by
    change ρ (u i) = 0
    rw [hφ (h.trans (map_zero φ).symm),map_zero])⟩

omit [IsDomain A] in
theorem surviving_live (hφ : Function.Injective φ) {u : Z → A} (hu : Live (ρ ∘ u)) :
    Live (surviving ρ φ u) := by
  obtain ⟨i,hi⟩ := hu
  change ρ (u i) ≠ 0 at hi
  refine ⟨i,?_⟩
  rw [surviving,ite_eq_right hi]
  exact fun h => hi (by rw [hφ (h.trans (map_zero φ).symm),map_zero])

omit [IsDomain A] in
theorem reduce_proportional (hφ : Function.Injective φ) {u v : Z → A}
    (hu : Live (ρ ∘ u)) (hv : Live (ρ ∘ v)) (h : Proportional (φ ∘ u) (φ ∘ v)) :
    Proportional (ρ ∘ u) (ρ ∘ v) := by
  apply (proportional_iff_minors hu hv).mpr
  intro i j
  have e := (proportional_iff_minors (lift_live ρ φ hφ hu) (lift_live ρ φ hφ hv)).mp h i j
  have he : u i * v j = v i * u j := hφ (by simpa [map_mul] using e)
  simpa [map_mul] using congrArg ρ he

theorem surviving_proportional (hφ : Function.Injective φ) {u v : Z → A}
    (hu : Live (ρ ∘ u)) (hv : Live (ρ ∘ v))
    (powers : ∀ i j, ρ (u i) ≠ 0 → ρ (v j) ≠ 0 →
      ∃ n : ℕ, (n : K) ≠ 0 ∧ (u i * v j)^n = (v i * u j)^n)
    (h : Proportional (ρ ∘ u) (ρ ∘ v)) :
    Proportional (surviving ρ φ u) (surviving ρ φ v) := by
  have he (i : Z) : ρ (v i) = 0 ↔ ρ (u i) = 0 := by
    obtain ⟨c,hc,hv⟩ := h
    change (ρ ∘ v) i = 0 ↔ _
    rw [hv]
    simp [hc]
  apply (proportional_iff_minors (surviving_live ρ φ hφ hu) (surviving_live ρ φ hφ hv)).mpr
  intro i j
  by_cases hi : ρ (u i) = 0
  · simp [surviving,hi,(he i).mpr hi]
  by_cases hj : ρ (v j) = 0
  · simp [surviving,hj,(he j).mp hj]
  obtain ⟨n,hn,hpow⟩ := powers i j hi hj
  have hred : ρ (u i * v j) = ρ (v i * u j) := by
    simpa [map_mul] using (proportional_iff_minors hu hv).mp h i j
  have hexact := lift_power_equality ρ hn (by rw [map_mul]; exact mul_ne_zero hi hj) hred hpow
  have hvi : ρ (v i) ≠ 0 := mt (he i).mp hi
  have huj : ρ (u j) ≠ 0 := mt (he j).mpr hj
  simpa [surviving,hi,hj,hvi,huj,map_mul] using congrArg φ hexact

end Specialization

section Deformation

/-- Integer exponents arise after clearing the denominators of a valuation. -/
def deform (u : Z → ℂ) (a : Z → ℕ) (t : ℝ) (i : Z) : ℂ := (t : ℂ) ^ a i * u i

theorem deformed_live {u : Z → ℂ} (a : Z → ℕ) {t : ℝ} (ht : t ≠ 0)
    (hu : Live u) : Live (deform u a t) := by
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht)) hi⟩

/-- Additive exponents on each occupied rectangle preserve the nonzero
two-by-two minors. Missing opposite corners have zero products. -/
theorem reflect_deformation {u v : Z → ℂ} (hu : Live u) (hv : Live v)
    {a b : Z → ℕ} {t : ℝ} (ht : t ≠ 0)
    (hadd : ∀ i j, u i * v j ≠ 0 → v i * u j ≠ 0 → a i + b j = b i + a j)
    (h : Proportional (deform u a t) (deform v b t)) : Proportional u v := by
  apply (proportional_iff_minors hu hv).mpr
  intro i j
  have he := (proportional_iff_minors (deformed_live a ht hu)
    (deformed_live b ht hv)).mp h i j
  unfold deform at he
  rw [mul_mul_mul_comm,mul_mul_mul_comm _ (v i),← pow_add,← pow_add] at he
  have nz (n : ℕ) := pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht)
  by_cases h1 : u i * v j = 0
  · rw [h1,mul_zero] at he
    rw [h1]
    exact ((mul_eq_zero.mp he.symm).resolve_left (nz _)).symm
  have h2 : v i * u j ≠ 0 := fun e =>
    (mul_ne_zero (nz _) h1) (he.trans (by rw [e,mul_zero]))
  rw [hadd i j h1 h2] at he
  exact mul_left_cancel₀ (nz _) he

private theorem zero_limit :
    (0 : ℝ) ∈ closure {t : ℝ | ∃ q : ℚ, 0 < q ∧ t = q} := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  refine ⟨q,⟨q,?_,rfl⟩,?_⟩
  · exact_mod_cast hq
  · simpa [Real.dist_eq,abs_of_pos hq] using hq'

variable [Fintype Z]

theorem gram_at_zero {u v : Z → ℂ} {a b : Z → ℕ}
    (h : ∀ q : ℚ, 0 < q → gram (deform u a q) (deform v b q) = 0) :
    gram (deform u a 0) (deform v b 0) = 0 := by
  have hc : Continuous (fun t : ℝ => gram (deform u a t) (deform v b t)) := by
    unfold gram deform
    apply continuous_finsetSum
    intro i _
    exact ((Complex.continuous_ofReal.pow _).mul continuous_const).mul
      ((Complex.continuous_ofReal.pow _).mul continuous_const).star
  have hs : IsClosed {t : ℝ | gram (deform u a t) (deform v b t) = 0} :=
    isClosed_eq hc continuous_const
  exact closure_minimal (by
    rintro t ⟨q,hq,rfl⟩
    exact h q hq) hs zero_limit

variable (ρ : A →+* K) (φ : A →+* ℂ)

omit [Fintype Z] [IsDomain A] in
theorem deform_zero {u : Z → A} {a : Z → ℕ}
    (hc : ∀ i, a i = 0 ↔ ρ (u i) ≠ 0) :
    deform (φ ∘ u) a 0 = surviving ρ φ u := by
  funext i
  by_cases h : ρ (u i) = 0
  · have hn := mt (hc i).mp (not_not.mpr h)
    simp [deform, surviving,h,zero_pow hn]
  · simp [deform,surviving,h,(hc i).mpr h]

/-- Hypotheses from the positive-matrix test applied to powers and
valuation deformations of the same two rows. -/
structure RowTest (u v : Z → A) (a b : Z → ℕ) : Prop where
  cuts : ∀ i, a i = 0 ↔ ρ (u i) ≠ 0
  cuts' : ∀ i, b i = 0 ↔ ρ (v i) ≠ 0
  powers : ∀ i j, ρ (u i) ≠ 0 → ρ (v j) ≠ 0 →
    ∃ n : ℕ, (n : K) ≠ 0 ∧ (u i * v j)^n = (v i * u j)^n
  additive : ∀ i j, φ (u i) * φ (v j) ≠ 0 → φ (v i) * φ (u j) ≠ 0 →
    a i + b j = b i + a j
  dichotomy : ∀ q : ℚ, 0 < q →
    Proportional (deform (φ ∘ u) a q) (deform (φ ∘ v) b q) ∨
    gram (deform (φ ∘ u) a q) (deform (φ ∘ v) b q) = 0

theorem survival (hφ : Function.Injective φ) {u v : Z → A} {a b : Z → ℕ}
    (hu : Live (ρ ∘ u)) (hv : Live (ρ ∘ v)) (h : RowTest ρ φ u v a b) :
    Proportional (ρ ∘ u) (ρ ∘ v) ↔ Proportional (φ ∘ u) (φ ∘ v) := by
  refine ⟨?_,reduce_proportional ρ φ hφ hu hv⟩
  intro hr
  have ht := surviving_proportional ρ φ hφ hu hv h.powers hr
  by_contra hn
  apply gram_ne_of_proportional (surviving_live ρ φ hφ hu) ht
  rw [← deform_zero ρ φ h.cuts,← deform_zero ρ φ h.cuts']
  apply gram_at_zero
  intro q hq
  apply (h.dichotomy q hq).resolve_left
  intro hp
  have htq : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  exact hn (reflect_deformation (lift_live ρ φ hφ hu) (lift_live ρ φ hφ hv)
    htq h.additive hp)

end Deformation

section Directions

variable [Fintype Z] [DecidableEq K] (ρ : A →+* K) (φ : A →+* ℂ)

/-- On the surviving rows the characteristic-zero Gram support is exactly
the direction test. Only overlapping rows need a deformation argument. -/
theorem direction_iff_gram (hφ : Function.Injective φ) {order : List Z}
    (all : ∀ i, i ∈ order) {u v : Z → A} (hu : Live (ρ ∘ u)) (hv : Live (ρ ∘ v))
    (ho : Proportional (φ ∘ u) (φ ∘ v) ∨ gram (φ ∘ u) (φ ∘ v) = 0)
    (ht : (∃ i, ρ (u i) ≠ 0 ∧ ρ (v i) ≠ 0) → ∃ a b, RowTest ρ φ u v a b) :
    direction order (ρ ∘ u) = direction order (ρ ∘ v) ↔ gram (φ ∘ u) (φ ∘ v) ≠ 0 := by
  constructor
  · intro hd
    have hp := of_direction_eq all hu hv hd
    have hov : ∃ i, ρ (u i) ≠ 0 ∧ ρ (v i) ≠ 0 := by
      obtain ⟨i,hi⟩ := hu
      obtain ⟨c,hc,he⟩ := hp
      refine ⟨i,hi,?_⟩
      change (ρ ∘ v) i ≠ 0
      rw [he]
      exact mul_ne_zero hc hi
    obtain ⟨a,b,h⟩ := ht hov
    exact gram_ne_of_proportional (lift_live ρ φ hφ hu) ((survival ρ φ hφ hu hv h).mp hp)
  · intro hn
    exact (reduce_proportional ρ φ hφ hu hv (ho.resolve_right hn)).direction_eq

omit [IsDomain A] in
theorem palette_bound [Fintype X] (hφ : Function.Injective φ) (order : List Z)
    (M : X → Z → A)
    (ho : ∀ x y, Proportional (φ ∘ M x) (φ ∘ M y) ∨ gram (φ ∘ M x) (φ ∘ M y) = 0) :
    ∃ P : Finset (Z → K), P.card ≤ Fintype.card Z ∧
      ∀ x, Live (ρ ∘ M x) → direction order (ρ ∘ M x) ∈ P := by
  let S := Finset.univ.filter fun x => Live (ρ ∘ M x)
  let c := fun x => direction order (ρ ∘ M x)
  let P := S.image c
  have pick (i : ↥P) : ∃ x ∈ S, c x = i.val := Finset.mem_image.mp i.property
  choose r hr hc using pick
  have live (i : ↥P) : Live (ρ ∘ M (r i)) := (Finset.mem_filter.mp (hr i)).2
  have orth (i j : ↥P) (hn : i ≠ j) :
      gram (φ ∘ M (r i)) (φ ∘ M (r j)) = 0 := by
    refine (ho (r i) (r j)).resolve_left fun h => hn ?_
    have e : c (r i) = c (r j) :=
      (reduce_proportional ρ φ hφ (live i) (live j) h).direction_eq
    exact Subtype.ext ((hc i).symm.trans (e.trans (hc j)))
  have hb := orthogonal_card (fun i => φ ∘ M (r i))
    (fun i => lift_live ρ φ hφ (live i)) orth
  refine ⟨P,by simpa using hb,?_⟩
  exact fun x hx => Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩)

variable {ι : Type} {D : ι → Type}

def gramRelation (M : Row D → Z → A) (x y : Row D) : Prop :=
  Live (ρ ∘ M x) ∧ Live (ρ ∘ M y) ∧ gram (φ ∘ M x) (φ ∘ M y) ≠ 0

/-- Stability of the Gram support with both rows live is the precise
Mal'tsev hypothesis needed for class sweeps. -/
theorem directions_congruence (hφ : Function.Injective φ) {order : List Z}
    (all : ∀ i, i ∈ order) (M : Row D → Z → A)
    (ho : ∀ x y, Proportional (φ ∘ M x) (φ ∘ M y) ∨ gram (φ ∘ M x) (φ ∘ M y) = 0)
    (ht : ∀ x y, (∃ i, ρ (M x i) ≠ 0 ∧ ρ (M y i) ≠ 0) →
      ∃ a b, RowTest ρ φ (M x) (M y) a b)
    (m : Malcev D)
    (hs : ∀ x y z u v w, gramRelation ρ φ M x u → gramRelation ρ φ M y v →
      gramRelation ρ φ M z w → gramRelation ρ φ M (mix m x y z) (mix m u v w)) :
    Congruence m (active (fun x => ρ ∘ M x)) (colorOf order (fun x => ρ ∘ M x)) := by
  have gr (x y) (hx : Live (ρ ∘ M x)) (hy : Live (ρ ∘ M y)) :=
    direction_iff_gram ρ φ hφ all hx hy (ho x y) (ht x y)
  have diag (x) (hx : Live (ρ ∘ M x)) : gramRelation ρ φ M x x :=
    ⟨hx,hx,(gr _ _ hx hx).mp rfl⟩
  constructor
  · intro x y z hx hy hz
    exact (hs x y z x y z (diag _ hx) (diag _ hy) (diag _ hz)).1
  · intro x y z u v w hx hy hz hu hv hw h1 h2 h3
    obtain ⟨ha,hb,hg⟩ := hs x y z u v w ⟨hx,hu,(gr x u hx hu).mp h1⟩
      ⟨hy,hv,(gr y v hy hv).mp h2⟩ ⟨hz,hw,(gr z w hz hw).mp h3⟩
    exact (gr _ _ ha hb).mpr hg

end Directions

end Holant.ClassicalSum

