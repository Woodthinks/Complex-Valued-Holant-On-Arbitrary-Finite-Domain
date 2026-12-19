import Holant.ChannelFlagTriangular
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# One elimination on a unitriangular matrix

Right multiplication by a shear clears the entries in one row
that increase a second weight. Every modified row has strictly
smaller first weight, apart from the row being cleared.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Triangular

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


variable {w z : D → ℝ} {g : (Matrix D D K)ˣ}

theorem down_iso (hg : Down w w g.val) : Iso w w g := by
  let _ : Invertible g.val := ⟨g.inv,g.inv_val,g.val_inv⟩
  have h : g.val.BlockTriangular w :=
    fun i j hl => not_ne_iff.mp fun he => hl.not_ge (hg i j he)
  have hh := blockTriangular_inv_of_blockTriangular h
  rw [← invOf_eq_nonsing_inv] at hh
  exact ⟨hg,fun i j e => le_of_not_gt fun hl => e (hh hl)⟩

def Strict (z : D → ℝ) (g : (Matrix D D K)ˣ) :=
  ∀ i j, z j ≤ z i → g.val i j = if i = j then 1 else 0

theorem strict_of_core (hg : Iso z z g) (hc : hg.core = 1) : Strict z g := by
  intro i j h
  rcases h.eq_or_lt with e|e
  · have ht := congrArg (fun u : (Matrix D D K)ˣ => u.val i j) hc
    change cut z z g.val i j = (1 : Matrix D D K) i j at ht
    simpa only [cut,Matrix.of_apply,ite_eq_left e.symm,Matrix.one_apply] using ht
  · rw [ite_eq_right (show i ≠ j from fun ht => e.ne (congrArg z ht.symm))]
    exact not_ne_iff.mp fun ht => e.not_ge (hg.1 _ _ ht)

def shear (i : D) (r : D → K) : Matrix D D K :=
  Matrix.of fun k j => if k = i then r j else 0

theorem mul_shear (A : Matrix D D K) (i : D) (r : D → K) (k j : D) :
    (A * shear i r) k j = A k i * r j := by
  simp [shear,Matrix.mul_apply]

theorem square (i : D) (r : D → K) (h : r i = 0) : shear i r * shear i r = 0 := by
  ext k j
  rw [mul_shear]
  simp [shear,h]

def clean (i : D) (r : D → K) (h : r i = 0) : (Matrix D D K)ˣ where
  val := 1 - shear i r
  inv := 1 + shear i r
  val_inv := by rw [sub_mul,one_mul,mul_add,mul_one,square i r h,add_zero,add_sub_cancel_right]
  inv_val := by rw [add_mul,one_mul,mul_sub,mul_one,square i r h,sub_zero,sub_add_cancel]

def moves (g : (Matrix D D K)ˣ) (w : D → ℝ) (i j : D) :=
  if w j < w i then g.val i j else 0

def strip (g : (Matrix D D K)ˣ) (w : D → ℝ) (i : D) :=
  clean i (moves g w i) (by simp [moves])

theorem strip_inv (g : (Matrix D D K)ˣ) (w : D → ℝ) (i : D) :
    Iso (-w) (-w) (strip g w i)⁻¹ := by
  apply down_iso
  intro k j h
  by_contra! e
  have ne : k ≠ j := by intro h; subst k; exact lt_irrefl _ e
  change (1 + shear i (moves g w i)) k j ≠ 0 at h
  by_cases he : k = i
  · subst k
    simp only [Pi.neg_apply,neg_lt_neg_iff] at e
    simp [shear,moves,ne,e.not_gt] at h
  · simp [shear,ne,he] at h

theorem strip_entry (g : (Matrix D D K)ˣ) (w : D → ℝ) (i k j : D) :
    (g * strip g w i).val k j =
      g.val k j - g.val k i * moves g w i j := by
  change (g.val * (1 - shear i (moves g w i))) k j = _
  rw [mul_sub,mul_one,Matrix.sub_apply,mul_shear]

theorem Strict.unmoved (h : Strict z g) (w : D → ℝ) (i k : D)
    (h₁ : z i ≤ z k) (h₂ : k ≠ i) (j : D) :
    (g * strip g w i).val k j = g.val k j := by
  rw [strip_entry,h k i h₁,ite_eq_right h₂,zero_mul,sub_zero]

theorem Strict.stable (h : Strict z g) (w : D → ℝ) (i : D) :
    Strict z (g * strip g w i) := by
  intro k j hkj
  rw [strip_entry]
  by_cases he : j = i
  · rw [he]
    simp [moves,h k i (he ▸ hkj)]
  rcases le_total (z j) (z i) with hj|hj
  · simp only [moves,h i j hj,ite_eq_right (Ne.symm he),ite_self,mul_zero,sub_zero]
    exact h _ _ hkj
  · rcases hj.eq_or_lt with hj|hj
    · simp only [moves,h i j hj.ge,ite_eq_right (Ne.symm he),ite_self,mul_zero,sub_zero]
      exact h _ _ hkj
    · have hk := hj.trans_le hkj
      rw [h k i hk.le,ite_eq_right (show k ≠ i from fun ht => hk.ne (congrArg z ht.symm)),
        zero_mul,sub_zero,h k j hkj]

theorem Strict.cleared (h : Strict z g) (w : D → ℝ) (i j : D)
    (e : (g * strip g w i).val i j ≠ 0) : w i ≤ w j := by
  by_contra! hl
  rw [strip_entry,h i i le_rfl] at e
  simp [moves,hl] at e


end Triangular

end Holant.Channel.Filtration