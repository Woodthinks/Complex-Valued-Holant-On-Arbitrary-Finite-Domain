import Holant.ClassicalDeformation
import Holant.ChannelDiscrete

/-! Only the two finite rows in a direction test need integer exponents.
A rational valuation gives the same test after clearing their denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Holant.ClassicalSum

open scoped Classical

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] (ρ : A →+* K)

def RowTestSupply : Prop :=
  ∀ {X Z : Type} [Fintype X] [Fintype Z] (F : X → Z → A) (φ : A →+* ℂ),
    Function.Injective φ → ConeGram (fun x => φ ∘ F x) →
    (∀ n : ℕ,0 < n → n ≤ Fintype.card Z → (n : K) ≠ 0) →
    ∀ {x y : X}, (∃ z,φ (F x z) ≠ 0 ∧ φ (F y z) ≠ 0) →
      ∃ a b,RowTest ρ φ (F x) (F y) a b

theorem OrderFunction.rowTestSupply (v : OrderFunction ρ) : RowTestSupply ρ := by
  intro X Z _ _ F φ hφ hc hp x y h
  exact ⟨_,_,row_test F ρ φ v hφ hc hp h⟩

structure RationalOrder where
  val : A → ℚ
  positive : ∀ x,0 ≤ val x
  cut : ∀ x,val x = 0 ↔ ρ x ≠ 0
  add : ∀ x y,x ≠ 0 → y ≠ 0 → val (x*y) = val x + val y

namespace RationalOrder

variable {ρ} (v : RationalOrder ρ)

def vary (φ : A →+* ℂ) (t : ℝ) (ht : 0 < t) : A →*₀ ℂ where
  toFun z := (↑(t ^ (v.val z : ℝ)) : ℂ) * φ z
  map_zero' := by rw [map_zero,mul_zero]
  map_one' := by rw [(v.cut 1).mpr (by rw [map_one]; exact one_ne_zero),Rat.cast_zero,
    Real.rpow_zero,Complex.ofReal_one,map_one,mul_one]
  map_mul' := by
    intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [v.add x y hx hy,Rat.cast_add,Real.rpow_add ht,Complex.ofReal_mul,map_mul]
    ac_rfl

theorem same_order {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : 0 < n)
    (h : x^n = y^n) : v.val x = v.val y := by
  have hnz : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have pow {z : A} (hz : z ≠ 0) (i : ℕ) : v.val (z^i) = i * v.val z := by
    induction i with
    | zero => rw [pow_zero,(v.cut 1).mpr (by rw [map_one]; exact one_ne_zero),Nat.cast_zero,zero_mul]
    | succ i ih => rw [pow_succ,v.add _ _ (pow_ne_zero _ hz) hz,ih,Nat.cast_succ,add_mul,one_mul]
  exact mul_left_cancel₀ hnz (by rw [← pow hx,← pow hy,h])

include v in
theorem rowTestSupply : RowTestSupply ρ := by
  intro X Z _ _ F φ hφ hc hp x y h
  let q (p : Bool × Z) := v.val (F (if p.1 then y else x) p.2)
  obtain ⟨d,hd,he⟩ := Holant.Channel.Mixing.clear_denominators q
  choose z hz using he
  have hpos (p : Bool × Z) : 0 ≤ z p := by
    have h : (0 : ℚ) ≤ (z p : ℚ) := (hz p) ▸ mul_nonneg hd.le (v.positive _)
    exact_mod_cast h
  let a (p : Bool × Z) : ℕ := (z p).toNat
  have ha (p : Bool × Z) : (a p : ℚ) = d * q p := by
    rw [hz,← Int.cast_natCast,Int.toNat_of_nonneg (hpos p)]
  obtain ⟨n,hn,hnZ,hnF⟩ := powered_rows hc.powers h
  have he (i j : Z) : (F x i * F y j)^n = (F y i * F x j)^n := by
    apply hφ
    rw [map_pow,map_pow,map_mul,map_mul]
    exact hnF i j
  have hcut (p : Bool × Z) : a p = 0 ↔ ρ (F (if p.1 then y else x) p.2) ≠ 0 := by
    rw [← v.cut,← Nat.cast_eq_zero (R := ℚ),ha,mul_eq_zero,or_iff_right hd.ne']
  refine ⟨fun i => a (false,i),fun i => a (true,i),fun i => hcut (false,i),fun i => hcut (true,i),
    fun i j _ _ => ⟨n,hp n hn hnZ,he i j⟩,?_,?_⟩
  · intro i j hl hr
    have hne {u w : A} (h : φ u * φ w ≠ 0) : u*w ≠ 0 :=
      fun e => h (by rw [← map_mul,e,map_zero])
    have hl' := hne hl
    have hr' := hne hr
    have hval := v.same_order hl' hr' hn (he i j)
    rw [v.add _ _ (mul_ne_zero_iff.mp hl').1 (mul_ne_zero_iff.mp hl').2,
      v.add _ _ (mul_ne_zero_iff.mp hr').1 (mul_ne_zero_iff.mp hr').2] at hval
    apply Nat.cast_injective (R := ℚ)
    simp only [Nat.cast_add,ha,q,Bool.false_eq_true,ite_false,ite_true,← mul_add,hval]
  · intro t ht
    have ht' : 0 < (t : ℝ) := Rat.cast_pos.mpr ht
    let u := (t : ℝ) ^ (d : ℝ)
    have hu : 0 < u := Real.rpow_pos_of_pos ht' _
    let ψ := v.vary φ u hu
    have hgram : Gram.Test (fun i j => ψ (F i j)) :=
      hc _ (powerClosure_of_multiplicative φ hφ (Function.uncurry F) ψ)
    have hread (p : Bool × Z) :
        ψ (F (if p.1 then y else x) p.2) =
          deform (φ ∘ F (if p.1 then y else x)) (fun i => a (p.1,i)) t p.2 := by
      have hα : (a p : ℝ) = (d : ℝ) * (q p : ℝ) := by exact_mod_cast ha p
      change (↑(u ^ (q p : ℝ)) : ℂ) * _ = (↑(t : ℝ) : ℂ) ^ a (p.1,p.2) * _
      have hp' : (p.1,p.2) = p := Prod.eta p
      rw [hp']
      rw [show u ^ (q p : ℝ) = (t : ℝ) ^ (a p : ℝ) by rw [hα,Real.rpow_mul ht'.le],
        Real.rpow_natCast,Complex.ofReal_pow]
      rfl
    have hx : (fun j => ψ (F x j)) = deform (φ ∘ F x) (fun i => a (false,i)) t :=
      funext fun j => hread (false,j)
    have hy : (fun j => ψ (F y j)) = deform (φ ∘ F y) (fun i => a (true,i)) t :=
      funext fun j => hread (true,j)
    exact hx ▸ hy ▸ Gram.dichotomy hgram x y

end RationalOrder
end Holant.ClassicalSum
