import Holant.ClassicalPositive
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Multiplicative deformations in the algebraic closure of powers

A polynomial identity on positive entrywise powers is a moment identity on
its finitely many monomials. Every multiplicative specialization preserving
zero and one respects the identity. The resulting row test applies only after
a common live column is found, allowing disjoint rows in the original table.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

variable {A K I X Z : Type} [CommRing A] [Field K]

/-- Membership in the algebraic closure of the sequence of positive powers. -/
def PowerClosure (u v : I → ℂ) : Prop :=
  ∀ p : MvPolynomial I ℂ, (∀ n : ℕ, 0 < n →
    MvPolynomial.eval (fun i => u i ^ n) p = 0) → MvPolynomial.eval v p = 0

theorem powerClosure_of_multiplicative (φ : A →+* ℂ) (hφ : Function.Injective φ)
    (u : I → A) (ψ : A →*₀ ℂ) : PowerClosure (φ ∘ u) (ψ ∘ u) := by
  classical
  intro p hp
  let mon := fun d : I →₀ ℕ => ∏ i ∈ d.support, u i ^ d i
  let g : ℂ → ℂ := ψ ∘ Function.invFun φ
  have hg (r : A) : g (φ r) = ψ r := congrArg ψ (Function.leftInverse_invFun hφ r)
  have hg0 : g 0 = 0 := by simpa only [map_zero] using hg 0
  let f := fun d : p.support => φ (mon d.val)
  let c := fun d : p.support => p.coeff d.val
  have hm : ∀ n : ℕ, 0 < n → n ≤ Fintype.card p.support → ∑ d, c d * f d ^ n = 0 := by
    intro n hn _
    have he := hp n hn
    rw [MvPolynomial.eval_eq,← Finset.sum_attach] at he
    refine Eq.trans (Finset.sum_congr rfl ?_) he
    intro d _
    unfold c f mon
    rw [map_prod,← Finset.prod_pow]
    apply congrArg (_ * ·)
    apply Finset.prod_congr rfl
    intro i _
    rw [map_pow,pow_right_comm]
    rfl
  have ht := moments_transfer f c hm g hg0
  rw [MvPolynomial.eval_eq,← Finset.sum_attach]
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro d _
  unfold c f mon
  rw [hg]
  simp only [map_prod,map_pow,Function.comp_apply]

/-- An integral valuation recorded after clearing denominators. -/
structure OrderFunction (ρ : A →+* K) where
  val : A → ℕ
  cut : ∀ z, val z = 0 ↔ ρ z ≠ 0
  add : ∀ x y, x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y

namespace OrderFunction

variable {ρ : A →+* K} (ν : OrderFunction ρ)

theorem one : ν.val 1 = 0 := (ν.cut _).mpr (by rw [map_one]; exact one_ne_zero)

def vary (φ : A →+* ℂ) (t : ℝ) : A →*₀ ℂ where
  toFun z := (t : ℂ) ^ ν.val z * φ z
  map_zero' := by rw [map_zero,mul_zero]
  map_one' := by rw [ν.one,pow_zero,map_one,mul_one]
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [ν.add x y hx hy,pow_add,map_mul]
    ac_rfl

theorem specialize (φ : A →+* ℂ) (hφ : Function.Injective φ) (u : I → A) (t : ℝ) :
    PowerClosure (φ ∘ u) (deform (φ ∘ u) (ν.val ∘ u) t) :=
  powerClosure_of_multiplicative φ hφ u (ν.vary φ t)

variable [IsDomain A]

theorem power {x : A} (hx : x ≠ 0) (n : ℕ) : ν.val (x^n) = n * ν.val x := by
  induction n with
  | zero => rw [pow_zero,ν.one,Nat.zero_mul]
  | succ n ih => rw [pow_succ,ν.add _ _ (pow_ne_zero _ hx) hx,ih,Nat.succ_mul]

theorem same_order {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n)
    (he : x^n = y^n) : ν.val x = ν.val y :=
  Nat.eq_of_mul_eq_mul_left hn (by rw [← ν.power hx,he,ν.power hy])

end OrderFunction

variable [Fintype X] [Fintype Z]

/-- The matched test on every Gram table in the closure of the powers. -/
def ConeGram (f : X → Z → ℂ) : Prop :=
  ∀ g : X → Z → ℂ, PowerClosure (Function.uncurry f) (Function.uncurry g) → Gram.Test g

theorem ConeGram.powers {f : X → Z → ℂ} (h : ConeGram f) : Powered f := by
  intro n hn _
  exact h _ (fun _ hp => hp n hn)

variable (F : X → Z → A) (ρ : A →+* K) (φ : A →+* ℂ) (ν : OrderFunction ρ)
  (hφ : Function.Injective φ) (hc : ConeGram (fun x => φ ∘ F x))
  (hk : ∀ n : ℕ, 0 < n → n ≤ Fintype.card Z → (n : K) ≠ 0)

include hc hφ in
theorem deformed_gram (t : ℝ) :
    Gram.Test (fun x => deform (φ ∘ F x) (ν.val ∘ F x) t) :=
  hc _ (ν.specialize φ hφ (Function.uncurry F) t)

variable [IsDomain A]

include hc hφ hk in
theorem row_test {x y : X}
    (h : ∃ z, φ (F x z) ≠ 0 ∧ φ (F y z) ≠ 0) :
    RowTest ρ φ (F x) (F y) (ν.val ∘ F x) (ν.val ∘ F y) := by
  obtain ⟨n,hn,hb,he⟩ := powered_rows hc.powers (x := x) (y := y) h
  have hp (i j : Z) : (F x i * F y j)^n = (F y i * F x j)^n := by
    apply hφ
    rw [map_pow,map_pow,map_mul,map_mul]
    exact he i j
  refine ⟨fun i => ν.cut _,fun i => ν.cut _,fun i j _ _ => ⟨n,hk n hn hb,hp i j⟩,?_,?_⟩
  · intro i j hu hv
    have nz {a b : A} (h : φ a * φ b ≠ 0) : a*b ≠ 0 :=
      fun e => h (by rw [← map_mul,e,map_zero])
    have h1 := nz hu
    have h2 := nz hv
    have hy := ν.same_order h1 h2 hn (hp i j)
    rw [ν.add _ _ (mul_ne_zero_iff.mp h1).1 (mul_ne_zero_iff.mp h1).2,
      ν.add _ _ (mul_ne_zero_iff.mp h2).1 (mul_ne_zero_iff.mp h2).2] at hy
    exact hy
  · intro q _
    exact Gram.dichotomy (deformed_gram F ρ φ ν hφ hc q) x y

include hc hφ hk ν in
/-- The actual survival statement. The reverse implication follows directly
from minors. In the forward implication proportionality itself supplies
the common column needed by the bounded-power lemma. -/
theorem cone_survival {x y : X}
    (hx : Live (ρ ∘ F x)) (hy : Live (ρ ∘ F y)) :
    Proportional (ρ ∘ F x) (ρ ∘ F y) ↔ Proportional (φ ∘ F x) (φ ∘ F y) := by
  refine ⟨?_,reduce_proportional ρ φ hφ hx hy⟩
  intro hr
  have h : ∃ z, φ (F x z) ≠ 0 ∧ φ (F y z) ≠ 0 := by
    obtain ⟨z,hz⟩ := hx
    obtain ⟨c,hn,he⟩ := hr
    have nz {u : A} (hu : ρ u ≠ 0) : φ u ≠ 0 :=
      fun e => hu (by rw [hφ (e.trans (map_zero φ).symm),map_zero])
    exact ⟨z,nz hz,nz (show (ρ ∘ F y) z ≠ 0 from by rw [he]; exact mul_ne_zero hn hz)⟩
  exact (survival ρ φ hφ hx hy (row_test F ρ φ ν hφ hc hk h)).mp hr

end Holant.ClassicalSum

