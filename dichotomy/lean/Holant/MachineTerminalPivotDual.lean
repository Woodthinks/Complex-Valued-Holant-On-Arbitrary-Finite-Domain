import Holant.ChannelFlagFactorLifts
import Holant.DescentPlace

/-! Explicit common-pivot factorization of an integral product table.
The same construction applies to its separately lifted conjugate table. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Finset
open scoped Classical

variable {O L J R : Type} [CommRing O] [Field L] [Fintype J] [DecidableEq J]
  {X Y : J → Type} {φ : O →+* L}
  (h : Data O R X Y) (r : R) (x : ∀ j,X j) (y : ∀ j,Y j)
  (u : O)

def pivotRegister : R → O := fun r' => h r' x y

def pivotPair : Matrices O X Y := fun j => Matrix.of fun b a =>
  u * h r (Function.update x j a) (Function.update y j b)

/-- The formulas are explicit so the conjugate table can use the
conjugate pivot and the same slice coordinates. -/
theorem Factor.pivot_integral {f : R → L} {P : Matrices L X Y}
    (factor : Factor φ h f P) (injective : Function.Injective φ)
    (hu : u * h r x y = 1) :
    h = product (pivotRegister h x y) (pivotPair h r x y u) := by
  have hh : φ (h r x y) ≠ 0 := by
    intro zero
    have q := congrArg φ hu
    simp [zero] at q
  let z : J → L := fun j => P j (y j) (x j)
  have hc : ∏ j,z j ≠ 0 := right_ne_zero_of_mul ((factor r x y).symm.trans_ne hh)
  have hz (j) : z j ≠ 0 := fun e => hc (prod_eq_zero (mem_univ j) e)
  have pair (j : J) : (pivotPair h r x y u j).map φ = (z j)⁻¹ • P j := by
    ext b a
    apply mul_left_cancel₀ (hz j)
    change z j * φ (u * h r (Function.update x j a) (Function.update y j b)) =
      z j * ((z j)⁻¹ * P j b a)
    rw [mul_inv_cancel_left₀ (hz j),map_mul,mul_comm,mul_assoc]
    unfold z
    rw [step factor,← mul_assoc,← map_mul,hu,map_one,one_mul]
  have reg : φ ∘ pivotRegister h x y = (∏ j,z j) • f := by
    funext i
    exact (factor i x y).trans (mul_comm _ _)
  funext i a b
  apply injective
  rw [factor,product_map,reg]
  simp only [product,pair,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    prod_mul_distrib,prod_inv_distrib]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hc,one_mul]

section Conjugate
variable {K : Type} [Field K] {ν : Descent.Place K}
  (h hstar : Data ν.A R X Y) (r : R) (x : ∀ j,X j) (y : ∀ j,Y j)
  (u ustar : ν.A)
  (starEntry : ∀ r x y,ν.A.subtype (hstar r x y) = star (ν.A.subtype (h r x y)))
  (starUnit : ν.A.subtype ustar = star (ν.A.subtype u))

include starEntry

omit [Fintype J] [DecidableEq J] in
theorem pivotRegister_star :
    ν.A.subtype ∘ pivotRegister hstar x y =
      fun s => star (ν.A.subtype (pivotRegister h x y s)) := by
  funext s
  exact starEntry s x y

include starUnit in
omit [Fintype J] in
theorem pivotPair_star (j : J) :
    (pivotPair hstar r x y ustar j).map ν.A.subtype =
      fun b a => star ((pivotPair h r x y u j).map ν.A.subtype b a) := by
  ext b a
  simp only [pivotPair,Matrix.map_apply,Matrix.of_apply,map_mul,starUnit,starEntry,star_mul]
  exact mul_comm _ _

end Conjugate
end Holant.Channel.Filtration.Rigid.Pieces
