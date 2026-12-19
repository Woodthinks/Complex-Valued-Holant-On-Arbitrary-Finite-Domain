import Holant.WeightFlow
import Holant.WeightStable

/-!
# Simultaneous deletion of edge labels

The vertex offsets have sum zero. This is sufficient for packed
products and avoids a connectedness assumption on the incidence graph.
The real analytic hypotheses are the logarithmic marginal condition and
invariance of the one-position spaces under filtered conditional means.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}

namespace Pattern
variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)] [∀ v, Fintype (A v)]
    (P : Pattern C D I A) (L : C → Submodule ℚ (D → ℚ)) (s : (Σ v,A v) → ℚ)

structure Selection where
  a : W → ℚ
  price : C → D → ℚ
  level : ℚ
  m : (Σ v,A v) → ℝ
  centered : ∑ v, a v = 0
  allowed : ∀ c, price c ∈ L c
  nonneg : ∀ x, level ≤ s x + (a x.1 + P.delta price x)
  flow : P.Flow m
  active : ∀ x, s x + (a x.1 + P.delta price x) = level ↔ 0 < m x
  edgewise : ∀ v x, 0 < m ⟨v,x⟩ ↔ ∀ i,
    P.survives m (P.pin ⟨v,i⟩).1 (P.label v i x)

variable {P L s} {V : ∀ v, Submodule ℝ (A v → ℝ)} {p : (Σ v,A v) → ℝ}

theorem Law.delete [Nonempty W] (h : P.Law L V p) (h' : P.Stable V p)
    (hs : lift s ∈ variations V) : Nonempty (P.Selection L s) := by
  let w := Classical.choice ‹Nonempty W›
  have h0 : P.Flow p := ⟨fun x => (h.positive x).le,h.total,h.equal⟩
  obtain ⟨x₀,_⟩ := h0.exists w
  have : Nonempty (Σ v,A v) := ⟨⟨w,x₀⟩⟩
  obtain ⟨t,k,m,hm⟩ := h.optimal s hs
  obtain ⟨n,hn,hactive⟩ := normalize hm
  let b := lift (shifted s t k)
  have hv : b ∈ variations V :=
    shifted_in hs (h.toAllows.incl (lift_mem hm.move)) h.toAllows.one k
  have hpos (x) : 0 ≤ b x := Rat.cast_nonneg.mpr (sub_nonneg.mpr (hm.prices _))
  have he (x) : b x = 0 ↔ 0 < n x := by
    simp only [b,lift,shifted,Rat.cast_eq_zero,sub_eq_zero,hactive x]
  have hface (v : W) (x : A v) : 0 < n ⟨v,x⟩ ↔ ∀ i,
      P.survives n (P.pin ⟨v,i⟩).1 (P.label v i x) := by
    obtain ⟨y,hy⟩ := hn.exists v
    rw [← he,h'.zero h.positive hv hpos v ⟨y,(he _).mpr hy⟩]
    apply forall_congr'
    intro i
    rw [hn.observed]
    exact exists_congr (fun z => and_congr_right fun _ => he ⟨v,z⟩)
  obtain ⟨a,z,ha,hz,ht⟩ := hm.move
  subst t
  exact ⟨a,z,k,n,ha,hz,hm.prices,hn,hactive,hface⟩

end Pattern
end Holant.Weight
