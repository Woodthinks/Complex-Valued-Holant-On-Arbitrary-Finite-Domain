import Holant.ChannelFlagStrong

/-!
# Unitriangular corrections

A filtration-preserving splitting can be normalized to act by the
identity on the associated graded vector spaces. Such corrections
form a coset. On the first differing layer coset multiplication reduces
to affine addition.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)
open Triangular

def Near (w : C → D → ℝ) (a : Group K C D) :=
  ∃ h : Filtered w w a, h.core = 1

variable {f : Tensor K C D} {w z : C → D → ℝ} {a b : Group K C D}

omit [Fintype C] [DecidableEq C] in
theorem Filtered.inv_core (ha : Filtered z w a) : ha.inv.core = ha.core⁻¹ := by
  funext c
  rfl

omit [Fintype C] [DecidableEq C] in
theorem Filtered.core_idem (ha : Filtered z w a) : ha.core_iso.core = ha.core := by
  funext c
  apply Units.ext
  ext i j
  change cut (z c) (w c) (cut (z c) (w c) (a c).val) i j = cut (z c) (w c) (a c).val i j
  by_cases e : w c i = z c j <;> simp [cut,e]

omit [Fintype C] [DecidableEq C] in
theorem Near.mul (ha : Near w a) (hb : Near w b) : Near w (a*b) := by
  obtain ⟨h,e⟩ := ha
  obtain ⟨k,d⟩ := hb
  exact ⟨h.mul k,by rw [Filtered.core_mul h k,e,d,one_mul]⟩

omit [Fintype C] [DecidableEq C] in
theorem Near.inv (ha : Near w a) : Near w a⁻¹ := by
  obtain ⟨h,e⟩ := ha
  exact ⟨h.inv,by rw [h.inv_core,e,inv_one]⟩

omit [Fintype C] [DecidableEq C] in
theorem Near.strict (ha : Near w a) (c : C) : Strict (w c) (a c) := by
  obtain ⟨h,e⟩ := ha
  exact strict_of_core (h c) (congrFun e c)

theorem Splits.normalize (h : Splits f) (hs : Safe (act a f) w) :
    ∃ b : Group K C D, Near w b ∧ act b (act a f) = grade (act a f) w := by
  obtain ⟨q,hq,hf⟩ := h a w hs
  have e := hq.initial hs
  rw [hf.grade_eq] at e
  refine ⟨hq.core⁻¹ * q,⟨hq.core_iso.inv.mul hq,?_⟩,?_⟩
  · rw [Filtered.core_mul hq.core_iso.inv hq,hq.core_iso.inv_core,hq.core_idem,inv_mul_cancel]
  · rw [act_mul,e,← act_mul,inv_mul_cancel,act_one]

end Packed

namespace Triangular

open Matrix Finset

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

theorem affine {w : D → ℝ} {A B C : (Matrix D D K)ˣ}
    (h : Strict w (B⁻¹*C)) {δ : ℝ}
    (e : ∀ i j, w j - w i < δ → A.val i j = B.val i j)
    {i j : D} (hij : w j - w i ≤ δ) :
    (A*B⁻¹*C).val i j = A.val i j - B.val i j + C.val i j := by
  have hu : (A*B⁻¹*C).val = (A.val-B.val) * (B⁻¹*C).val + C.val := by
    rw [sub_mul,← Units.val_mul,← Units.val_mul,mul_inv_cancel_left,sub_add_cancel,mul_assoc]
  rw [hu,Matrix.add_apply,Matrix.mul_apply,sum_eq_single_of_mem j (mem_univ _)]
  · rw [h j j le_rfl,ite_eq_left rfl,mul_one,Matrix.sub_apply]
  intro k _ hk
  by_cases he : w j ≤ w k
  · rw [h k j he,ite_eq_right hk,mul_zero]
  · rw [Matrix.sub_apply,e i k (by linarith),sub_self,zero_mul]

end Triangular

end Holant.Channel.Filtration