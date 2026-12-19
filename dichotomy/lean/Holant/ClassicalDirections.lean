import Holant.ClassicalDistribution
import Holant.ClassicalPolar

/-!
# Matched Gram tables from row directions

A nonzero row has a projective direction. Its class weight is its squared
norm. The Gram table vanishes across distinct directions and factors as
the product of the two row weights in one direction. This realizes the
diagonal test on the algebraic closure through the ordinary cross tests.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open scoped Classical

variable {X Y Z U : Type} [Fintype X] [Fintype Z]

theorem tested_of_classes (q : X → Y) (w : X → ℝ) (g : X → X → ℝ)
    (hc : ∀ x y, g x y ≠ 0 → 0 < w x ∧ 0 < w y ∧ q x = q y)
    (he : ∀ x y, 0 < w x → 0 < w y → q x = q y → g x y = w x * w y) :
    Tested g := by
  let S := Finset.univ.filter fun x => 0 < w x
  let C := S.image q
  let e := (Fintype.equivFin (↥C)).symm
  let F := fun i => S.filter fun x => q x = (e i).val
  let f := fun i => (Fintype.equivFin (↥(F i))).symm
  let elem := fun i j => (f i j).val
  have pos (i j) : 0 < w (elem i j) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (f i j).property).1).2
  have clr (i j) : q (elem i j) = (e i).val := (Finset.mem_filter.mp (f i j).property).2
  let P : Classes X := {
    n := Fintype.card (↥C)
    b := fun i => Fintype.card (↥(F i))
    slot := elem
    index := fun i k x y h => e.injective (Subtype.ext
      ((clr i x).symm.trans ((congrArg q h).trans (clr k y))))
    injective := fun i _ _ h => (f i).injective (Subtype.ext h)
    wt := fun i j => w (elem i j)
    positive := pos
    inhabited := by
      intro i
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (e i).property
      exact ⟨(f i).symm ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩⟩ }
  apply P.tested g
  · intro x y h
    obtain ⟨hx,hy,hq⟩ := hc x y h
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have hys : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
    let c : ↥C := ⟨q x,Finset.mem_image_of_mem q hxs⟩
    let i := e.symm c
    have hi : q x = (e i).val := by simp [i,c]
    let a : ↥(F i) := ⟨x,Finset.mem_filter.mpr ⟨hxs,hi⟩⟩
    let b : ↥(F i) := ⟨y,Finset.mem_filter.mpr ⟨hys,hq.symm.trans hi⟩⟩
    refine ⟨i,(f i).symm a,(f i).symm b,?_,?_⟩
    · exact congrArg Subtype.val ((f i).apply_symm_apply a)
    exact congrArg Subtype.val ((f i).apply_symm_apply b)
  exact fun i j k => he _ _ (pos i j) (pos i k) ((clr i j).trans (clr i k).symm)

namespace Gram

def weight (u : Z → ℂ) : ℝ := ∑ z, Complex.normSq (u z)

theorem positive_iff (u : Z → ℂ) : 0 < weight u ↔ Live u := by
  constructor
  · intro h
    by_contra! hn
    unfold Live at hn
    push Not at hn
    simp [weight,hn] at h
  · rintro ⟨z,hz⟩
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨z,Finset.mem_univ z,Complex.normSq_pos.mpr hz⟩

theorem factor {u v : Z → ℂ} (h : Proportional u v) :
    Complex.normSq (gram u v) = weight u * weight v := by
  obtain ⟨c,_,hv⟩ := h
  have hg : gram u v = c * gram u u := by
    simp only [gram,hv,Finset.mul_sum,mul_assoc]
  have hw : weight v = Complex.normSq c * weight u := by
    simp only [weight,hv,map_mul,Finset.mul_sum]
  rw [hg,hw,map_mul,self_eq,Complex.normSq_ofReal]
  unfold weight
  ring

theorem test_of_split {f : X → Z → ℂ}
    (h : ∀ x y, Proportional (f x) (f y) ∨ gram (f x) (f y) = 0) : Test f := by
  let order := (Finset.univ (α := Z)).toList
  have all : ∀ i, i ∈ order := by simp [order]
  apply tested_of_classes (fun x => direction order (f x)) (fun x => weight (f x))
  · intro x y he
    have hn := Complex.normSq_eq_zero.not.mp he
    have hp := (h x y).resolve_right hn
    have live (u v : Z → ℂ) (h : gram u v ≠ 0) : 0 < weight u := by
      rw [positive_iff]
      by_contra! hh
      unfold Live at hh
      push Not at hh
      exact h (by simp [gram,hh])
    exact ⟨live _ _ hn,live _ _ (by rw [← conjugate]; exact star_ne_zero.mpr hn),
      hp.direction_eq⟩
  exact fun x y hx hy hd => factor (of_direction_eq all
    ((positive_iff _).mp hx) ((positive_iff _).mp hy) hd)

end Gram

theorem Polar.test_cone (j : X → Z → U) {S : Set (U → ℂ)}
    (h : ∀ f ∈ S, ∀ g ∈ S, Powered (Polar.cross j f g))
    {w : U → ℂ} (hw : w ∈ Interpolation.cone S) :
    Gram.Test (fun x z => w (j x z)) :=
  Gram.test_of_split (Polar.split_cone j h hw)

end Holant.ClassicalSum

