import Holant.ChannelFlagUnitPalette
import Holant.ScalarLattice
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The group of phases that are units at a specified place is divisible.
Integer relations therefore suffice to find phase corrections that
simultaneously preserve the two normalizations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {X Y A : Type} [Fintype X] [Fintype Y] [AddCommGroup A]

open Channel.Filtration.Local
variable {k : Type} [Field k] (v : Descent.Place k)

theorem phase_norm (a : ℂ) : star a * a = 1 ↔ Complex.normSq a = 1 := by
  rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_eq_one]

theorem unit_root {a : ℂ} {n : ℕ} (hn : n ≠ 0) (h : UnitPhase v (a^n)) : UnitPhase v a := by
  obtain ⟨h1,h2⟩ := h
  rw [phase_norm,map_pow] at h1
  rw [map_pow] at h2
  exact ⟨(phase_norm a).mpr ((pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn).mp h1),
    (pow_eq_one_iff_of_nonneg zero_le hn).mp h2⟩

def phases : Subgroup ℂˣ where
  carrier := {a | UnitPhase v a}
  one_mem' := by change UnitPhase v 1; simp [UnitPhase]
  mul_mem' := fun {x y} hx hy => UnitPhase.mul hx hy
  inv_mem' := by
    intro a ha
    change UnitPhase v (a:ℂ) at ha
    change UnitPhase v (↑(a⁻¹) : ℂ)
    rw [Units.val_inv_eq_inv_val]
    exact ⟨by rw [star_inv₀,← mul_inv,ha.1,inv_one],by rw [map_inv₀,ha.2,inv_one]⟩

abbrev Unit := Additive (phases v)

instance divisible : DivisibleBy (Unit v) ℤ := by
  let _ : DivisibleBy (Unit v) ℕ := by
    refine divisibleByOfSMulRightSurj _ _ ?_
    intro n hn x
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul.val : ℂ) (Nat.pos_of_ne_zero hn)
    have h0 : z ≠ 0 := fun e => x.toMul.val.ne_zero (by rw [← hz,e,zero_pow hn])
    have hu := unit_root v hn (a := z) (by rw [hz]; exact x.toMul.property)
    let a : phases v := ⟨Units.mk0 z h0,hu⟩
    refine ⟨Additive.ofMul a,?_⟩
    change a ^ n = x.toMul
    exact Subtype.ext (Units.ext (show (a.val : ℂ) ^ n = _ from hz))
  exact AddGroup.divisibleByIntOfDivisibleByNat _

variable {v}
def Unit.read (x : Unit v) : ℂ := x.toMul.val

theorem Unit.phase (x : Unit v) : UnitPhase v x.read := x.toMul.property
theorem Unit.nonzero (x : Unit v) : x.read ≠ 0 := x.toMul.val.ne_zero

def toUnit {a : ℂ} (h : UnitPhase v a) : Unit v :=
  Additive.ofMul ⟨Units.mk0 a (right_ne_zero_of_mul (h.1.trans_ne one_ne_zero)),h⟩

@[simp] theorem read_unit {a : ℂ} (h : UnitPhase v a) : (toUnit h).read = a := rfl

@[simp] theorem Unit.read_zero : (0 : Unit v).read = 1 := rfl
@[simp] theorem Unit.read_add (x y : Unit v) : (x+y).read = x.read * y.read := rfl
@[simp] theorem Unit.read_neg (x : Unit v) : (-x).read = (x.read)⁻¹ :=
  Units.val_inv_eq_inv_val x.toMul.val
theorem Unit.read_zsmul (n : ℤ) (x : Unit v) : (n • x).read = x.read ^ n := by
  change (↑(x.toMul.val ^ n) : ℂ) = _
  exact Units.val_zpow_eq_zpow_val x.toMul.val n

omit [Fintype X] in
theorem Unit.read_sum (f : X → Unit v) (s : Finset X) :
    (∑ i ∈ s, f i).read = ∏ i ∈ s, (f i).read := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,read_add,ih]

end Holant.PhaseFlow
