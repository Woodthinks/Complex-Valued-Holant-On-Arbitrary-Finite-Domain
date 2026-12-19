import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational price elimination

Elimination keeps each inequality as a nonnegative multiplier of the
original rows. A single finite collection thus works for every cost.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]

abbrev Rows (ι : Type) := Finset (ι → ℚ)

def Holds (A : Rows ι) (b : ι → ℚ) := ∀ w ∈ A, 0 ≤ w ⬝ᵥ b

def cross (z u v : ι → ℚ) := (- (v ⬝ᵥ z)) • u + (u ⬝ᵥ z) • v

def eliminate (A : Rows ι) (z : ι → ℚ) :=
  {w ∈ A | w ⬝ᵥ z = 0} ∪
  (({u ∈ A | 0 < u ⬝ᵥ z} ×ˢ {v ∈ A | v ⬝ᵥ z < 0}).image fun p => cross z p.1 p.2)

theorem cross_dot (z u v t : ι → ℚ) :
    (cross z u v) ⬝ᵥ t = -(v ⬝ᵥ z) * (u ⬝ᵥ t) + (u ⬝ᵥ z) * (v ⬝ᵥ t) := by
  rw [cross,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]

theorem cases_row {A : Rows ι} {z w : ι → ℚ} (h : w ∈ eliminate A z) :
    (w ∈ A ∧ w ⬝ᵥ z = 0) ∨
    ∃ u ∈ A, ∃ v ∈ A, 0 < u ⬝ᵥ z ∧ v ⬝ᵥ z < 0 ∧ cross z u v = w := by
  rcases mem_union.mp h with hz|hm
  · exact Or.inl (mem_filter.mp hz)
  obtain ⟨⟨u,v⟩,e,rfl⟩ := mem_image.mp hm
  obtain ⟨hu,hv⟩ := mem_product.mp e
  exact Or.inr ⟨u,(mem_filter.mp hu).1,v,(mem_filter.mp hv).1,
    (mem_filter.mp hu).2,(mem_filter.mp hv).2,rfl⟩

variable {A : Rows ι} {z b : ι → ℚ}

theorem eliminate_zero {w : ι → ℚ} (h : w ∈ eliminate A z) : w ⬝ᵥ z = 0 := by
  rcases cases_row h with hw|⟨u,_,v,_,_,_,rfl⟩
  · exact hw.2
  rw [cross_dot]
  ring

def price (z b u : ι → ℚ) := -(u ⬝ᵥ b) / (u ⬝ᵥ z)

theorem prices (h : Holds (eliminate A z) b) (u v : ι → ℚ)
    (hu : u ∈ A) (hv : v ∈ A) (hp : 0 < u ⬝ᵥ z) (hn : v ⬝ᵥ z < 0) :
    price z b u ≤ price z b v := by
  have hw : cross z u v ∈ eliminate A z :=
    mem_union_right _ (mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨mem_filter.mpr ⟨hu,hp⟩,mem_filter.mpr ⟨hv,hn⟩⟩,rfl⟩)
  have t := h _ hw
  rw [cross_dot] at t
  rw [price,price,div_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff_of_neg hn]
  linarith

theorem price_interval (h : Holds (eliminate A z) b) :
    ∃ q : ℚ, (∀ u ∈ A, 0 < u ⬝ᵥ z → price z b u ≤ q) ∧
      (∀ v ∈ A, v ⬝ᵥ z < 0 → q ≤ price z b v) := by
  by_cases hl : {u ∈ A | 0 < u ⬝ᵥ z}.Nonempty
  · obtain ⟨u,hu,hs⟩ := exists_max_image _ (price z b) hl
    refine ⟨price z b u,fun a ha he => hs a (mem_filter.mpr ⟨ha,he⟩),?_⟩
    exact fun a ha he => prices h u a (mem_filter.mp hu).1 ha (mem_filter.mp hu).2 he
  have l (q : ℚ) : ∀ u ∈ A, 0 < u ⬝ᵥ z → price z b u ≤ q :=
    fun u hu he => (hl ⟨u,mem_filter.mpr ⟨hu,he⟩⟩).elim
  by_cases hr : {u ∈ A | u ⬝ᵥ z < 0}.Nonempty
  · obtain ⟨u,_,hs⟩ := exists_min_image _ (price z b) hr
    exact ⟨_,l (price z b u),fun a ha he => hs a (mem_filter.mpr ⟨ha,he⟩)⟩
  exact ⟨0,l 0,fun u hu he => (hr ⟨u,mem_filter.mpr ⟨hu,he⟩⟩).elim⟩

theorem price_exists (h : Holds (eliminate A z) b) :
    ∃ q : ℚ, Holds A (b + q • z) := by
  obtain ⟨q,lo,hi⟩ := price_interval h
  refine ⟨q,fun u hu => ?_⟩
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
  rcases lt_trichotomy (u ⬝ᵥ z) 0 with e|e|e
  · have k := (le_div_iff_of_neg e).mp (hi u hu e)
    linarith
  · rw [e,mul_zero,add_zero]
    exact h _ (mem_union_left _ (mem_filter.mpr ⟨hu,e⟩))
  have k := (div_le_iff₀ e).mp (lo u hu e)
  linarith

end Holant.Weight
