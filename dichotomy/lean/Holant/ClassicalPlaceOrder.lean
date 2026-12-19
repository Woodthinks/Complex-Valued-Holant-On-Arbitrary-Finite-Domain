import Holant.ClassicalRationalDeformation
import Holant.ChannelFlagOrderExtension
import Holant.ChannelFlagGaussContent

/-! The fixed descent place supplies the rational orders for the direction
test, including entries in the full complex valuation ring. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open ClassicalSum
open scoped Classical

def rationalOrder {k : Type} [Field k] (v : Place k) {p : ℕ} [CharP k p]
    (hp : p.Prime) (hv : v.Rational p) : RationalOrder v.reduce where
  val z := if z = 0 then 1 else v.totalOrd hp z
  positive z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [ite_eq_right hz]
    have hx : (z : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
    obtain ⟨q,hq⟩ := hv z hx
    rw [v.totalOrd_has hp hx hq]
    apply (v.power_strict hp.ne_zero).le_iff_ge.mp
    rw [power_zero,map_one,← hq]
    exact (v.A.valuation_le_one_iff _).mpr z.property
  cut z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [ite_eq_right hz,v.unit_iff]
    have hx : (z : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
    obtain ⟨q,hq⟩ := hv z hx
    rw [v.totalOrd_has hp hx hq,hq,← map_one (v.A.valuation),← power_zero p]
    exact (v.power_strict hp.ne_zero).injective.eq_iff.symm
  add x y hx hy := by
    rw [ite_eq_right hx,ite_eq_right hy,ite_eq_right (mul_ne_zero hx hy)]
    exact v.totalOrd_mul hp (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e))

end Holant.Descent.Place
