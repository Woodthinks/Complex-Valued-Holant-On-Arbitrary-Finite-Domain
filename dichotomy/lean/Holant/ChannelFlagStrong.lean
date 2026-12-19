import Holant.ChannelFlagClosed

/-!
# Splitting all admissible filtrations from the block test

A blockwise test with a prescribed splitting gives a stronger
conclusion than closedness. It supplies a filtration-preserving
change of basis that fixes the leading part. This extra information
will allow us to descend the splitting from a regular graph cover.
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

def Splits (f : Tensor K C D) :=
  ∀ g : Group K C D, ∀ w, Safe (act g f) w →
    ∃ a : Group K C D, Filtered w w a ∧ Fixed (act a (act g f)) w

def BlockSplits (p : C → D → D) (f : Tensor K C D) :=
  ∀ g : Group K C D, Physical.Respects p g → ∀ w, Safe (act g f) w →
    ∃ a : Group K C D, Physical.Respects p a ∧ Filtered w w a ∧ Fixed (act a (act g f)) w

variable {p : C → D → D} {g q : Group K C D} {f : Tensor K C D}
    {z w : C → D → ℝ}

omit [Fintype C] [DecidableEq C] in
theorem Filtered.core_iso (hg : Filtered z w g) : Filtered z w hg.core :=
  fun c => (hg c).core_iso

omit [Fintype C] [DecidableEq C] in
theorem Filtered.core_mul {v : C → D → ℝ} (hg : Filtered z w g) (hq : Filtered v z q) :
    (hg.mul hq).core = hg.core * hq.core :=
  funext fun c => (hg c).core_mul (hq c)

omit [Fintype C] [DecidableEq C] in
theorem Filtered.of_blocks (h : Physical.Respects p g) (hz : Physical.Separates p z) :
    Filtered z z g := fun c =>
  ⟨fun i j e => ((hz c i j).mpr ((h c).1 i j e)).le,
    fun i j e => ((hz c i j).mpr ((h c).2 i j e)).le⟩

omit [Fintype C] [DecidableEq C] in
theorem Filtered.of_blocks_core (h : Physical.Respects p g) (hz : Physical.Separates p z) :
    (Filtered.of_blocks h hz).core = g := by
  funext c
  apply Units.ext
  ext i j
  change cut (z c) (z c) (g c).val i j = (g c).val i j
  by_cases e : (g c).val i j = 0
  · simp [cut,e]
  simp [cut,(hz c i j).mpr ((h c).1 i j e)]

omit [Fintype C] [DecidableEq C] in
theorem Filtered.core_reverse (hg : Filtered z w g) :
    Filtered (-z) (-w) hg.core := by
  intro c
  constructor <;> intro i j h
  · exact (congrArg Neg.neg (cut_same (show cut (z c) (w c) (g c).val i j ≠ 0 from h))).le
  · exact (congrArg Neg.neg (cut_same (show cut (w c) (z c) (g c).inv i j ≠ 0 from h))).le

theorem Filtered.core_fixed (hg : Filtered z w g) (hf : Fixed f z) : Fixed (act hg.core f) w :=
  Fixed.of_opposite (hg.core_iso.safe hf.safe) (hg.core_reverse.safe hf.neg.safe)

theorem Filtered.reduce (h : Filtered z z g) (hs : Safe (act g f) w)
    (hf : Fixed (act h.core f) w) :
    ∃ a : Group K C D, Filtered w w a ∧ Fixed (act a (act g f)) w := by
  obtain ⟨a,b,e,ha,hb⟩ := h.split w
  have he : act g f = act a (act b (act h.core f)) :=
    (congrArg (fun q => act q f) e).trans (by rw [act_mul,act_mul])
  rw [he] at hs ⊢
  refine ⟨a⁻¹,ha.inv,?_⟩
  rw [← act_mul,inv_mul_cancel,act_one]
  exact Fixed.of_opposite (ha.safe_iff.mp hs) (hb.safe hf.neg.safe)

theorem split_filtered (h : Filtered z z g) (hf : Fixed f z)
    (hz : Physical.Separates p z) (ht : BlockSplits p f) (hs : Safe (act g f) w) :
    ∃ a : Group K C D, Filtered w w a ∧ Fixed (act a (act g f)) w := by
  have h₀ := hs.restrict z
  rw [h.initial hf.safe,hf.grade_eq] at h₀
  obtain ⟨q,hq,hq',hqf⟩ := ht h.core (h.blocks hz) w h₀
  have hu := (Filtered.of_blocks hq hz).mul h
  have he : Fixed (act hu.core f) w := by
    rw [Filtered.core_mul (Filtered.of_blocks hq hz) h,Filtered.of_blocks_core hq hz,act_mul]
    exact hqf
  have hv : Safe (act (q*g) f) w := by rw [act_mul]; exact hq'.safe hs
  obtain ⟨a,ha,hf'⟩ := hu.reduce hv he
  refine ⟨a*q,ha.mul hq',?_⟩
  rw [act_mul,← act_mul q g]
  exact hf'

theorem splits_of_graded (h : Graded p f) (ht : BlockSplits p f) : Splits f := by
  obtain ⟨z,hz,hf⟩ := h
  intro g w hs
  obtain ⟨v,l,r,e,hl,hr⟩ := reduce_pair z w g
  rw [e,act_mul] at hs ⊢
  obtain ⟨a,ha,ha'⟩ := split_filtered hr hf hz ht (hl.safe_iff.mp hs)
  refine ⟨hl.core * a * l⁻¹, (hl.core_iso.mul ha).mul hl.inv,?_⟩
  rw [← act_mul,mul_assoc,inv_mul_cancel,mul_one,act_mul]
  exact hl.core_fixed ha'

theorem Splits.closed (h : Splits f) : Closed f := by
  intro g w hs
  obtain ⟨a,ha,hf⟩ := h g w hs
  have e := ha.initial hs
  rw [hf.grade_eq] at e
  refine ⟨ha.core⁻¹ * (a * g),?_⟩
  rw [act_mul,act_mul,e,← act_mul,inv_mul_cancel,act_one]


end Packed

end Holant.Channel.Filtration