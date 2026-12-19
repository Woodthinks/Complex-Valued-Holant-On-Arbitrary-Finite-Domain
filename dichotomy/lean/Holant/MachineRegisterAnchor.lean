import Holant.ChannelFlagFactorLifts

/-!
# Canonical factors read at a nonzero anchor

The machine changes one argument at a time. The registered vector
absorbs the entire value of the anchor, while each pair matrix has
entry one at its own anchor. These formulas apply unchanged after
a field embedding into an algebraic closure.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Finset

variable {K Ω I R : Type} [Field K] [Field Ω] [Fintype I] [DecidableEq I]
  {X Y : I → Type} {φ : K →+* Ω}
  {h : Data K R X Y} {f : R → Ω} {P : Matrices Ω X Y}

abbrev Point (R : Type) {I : Type} (X Y : I → Type) := R × (∀ i,X i) × (∀ i,Y i)

def head (h : Data K R X Y) (z : Point R X Y) := h z.1 z.2.1 z.2.2

def main (h : Data K R X Y) (z : Point R X Y) : R → K :=
  fun r => h r z.2.1 z.2.2

def arc (h : Data K R X Y) (z : Point R X Y) : Matrices K X Y :=
  fun i => Matrix.of fun b a =>
    (head h z)⁻¹ * h z.1 (Function.update z.2.1 i a) (Function.update z.2.2 i b)

theorem Factor.anchor (w : Factor φ h f P) {z : Point R X Y} (nz : head h z ≠ 0) :
    h = product (main h z) (arc h z) ∧
    (∃ c : Ω, c ≠ 0 ∧ φ ∘ main h z = c • f) ∧
    ∀ j, ∃ c : Ω, c ≠ 0 ∧ (arc h z j).map φ = c • P j := by
  let m := fun i => P i (z.2.2 i) (z.2.1 i)
  have n := (map_ne_zero φ).mpr nz
  have he := (w z.1 z.2.1 z.2.2).symm.trans_ne n
  have hm : ∏ i, m i ≠ 0 := right_ne_zero_of_mul he
  have hi (i) : m i ≠ 0 := Finset.prod_ne_zero_iff.mp hm i (mem_univ _)
  have ha (i) : (arc h z i).map φ = (m i)⁻¹ • P i := by
    ext b a
    apply mul_left_cancel₀ (hi i)
    simp only [arc,Matrix.map_apply,Matrix.of_apply,map_mul,map_inv₀,Matrix.smul_apply,
      smul_eq_mul,mul_inv_cancel_left₀ (hi i)]
    rw [mul_comm, mul_assoc]
    unfold m
    rw [step w,← mul_assoc,show φ (h z.1 z.2.1 z.2.2) = φ (head h z) from rfl,
      inv_mul_cancel₀ n,one_mul]
  have hk : φ ∘ main h z = (∏ i, m i) • f :=
    funext fun r => (w r z.2.1 z.2.2).trans (mul_comm _ _)
  refine ⟨?_,⟨_,hm,hk⟩,fun i => ⟨_,inv_ne_zero (hi i),ha i⟩⟩
  funext r x y
  apply φ.injective
  rw [w,product_map,hk]
  simp only [product,ha,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    prod_mul_distrib,prod_inv_distrib]
  rw [mul_mul_mul_comm,mul_inv_cancel₀ hm,one_mul]

omit [Fintype I] in
theorem arc_one {z : Point R X Y} (nz : head h z ≠ 0) (i : I) :
    arc h z i (z.2.2 i) (z.2.1 i) = 1 := by
  simp only [arc,Matrix.of_apply,Function.update_eq_self]
  exact inv_mul_cancel₀ nz

end Holant.Channel.Filtration.Rigid.Pieces
