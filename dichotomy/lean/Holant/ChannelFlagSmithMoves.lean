import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Integral pivot operations

The column permutation and the simultaneous row shears are defined
over a commutative ring. We use the same operations after inclusion
in a field and after passage to a residue field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]


def permute (e : Equiv.Perm D) : Matrix D D R :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem permute_right (M : Matrix D D R) (e : Equiv.Perm D) (i j : D) :
    (M * permute (R := R) e) i j = M i (e j) := by
  simp [Matrix.mul_apply,permute]

def perm (e : Equiv.Perm D) : (Matrix D D R)ˣ :=
  ⟨permute e,permute e.symm,
    by ext i j; rw [permute_right]; simp [permute,Matrix.one_apply],
    by ext i j; rw [permute_right]; simp [permute,Matrix.one_apply]⟩

theorem perm_action (φ : R →+* K) (M : Matrix D D K) (e : Equiv.Perm D) (i j : D) :
    (M * φ.mapMatrix (perm e).val) i j = M i (e j) := by
  have h : φ.mapMatrix (perm e).val = permute e := by
    ext a b
    by_cases he : a = e b <;> simp [perm,permute,he]
  rw [h,permute_right]

def shear (a : D) (v : D → R) : Matrix D D R :=
  1 + Matrix.of fun i j => if j = a then v i else 0

theorem shear_left (a : D) (v : D → R) (M : Matrix D D R) (i j : D) :
    (shear a v * M) i j = M i j + v i * M a j := by
  rw [shear,add_mul,one_mul]
  simp [Matrix.mul_apply]

theorem shear_inv (a : D) (v : D → R) (h : v a = 0) : shear a v * shear a (-v) = 1 := by
  ext i j
  rw [shear_left]
  by_cases hj : j = a
  · subst j
    simp [shear,h]
  simp [shear,hj,Ne.symm hj]

def clearRows (a : D) (v : D → R) (h : v a = 0) : (Matrix D D R)ˣ :=
  ⟨shear a (-v),shear a v,
    by simpa only [neg_neg] using shear_inv a (-v) (by simp [h]), shear_inv a v h⟩

theorem clear_action (φ : R →+* K) (M : Matrix D D K) {a : D} {v : D → R}
    (h : v a = 0) (i j : D) :
    (φ.mapMatrix (clearRows a v h).val * M) i j = M i j - φ (v i) * M a j := by
  have e : φ.mapMatrix (clearRows a v h).val = shear a (fun i => -φ (v i)) := by
    ext i j
    by_cases hj : j = a <;> by_cases he : i = j <;>
      simp [clearRows,shear,hj,he,Matrix.one_apply]
  rw [e,shear_left,neg_mul,sub_eq_add_neg]

def flip (U : (Matrix D D R)ˣ) : (Matrix D D R)ˣ :=
  ⟨U.val.transpose,U.inv.transpose,
   by rw [← transpose_mul,U.inv_val,transpose_one],
   by rw [← transpose_mul,U.val_inv,transpose_one]⟩

theorem flip_mul (φ : R →+* K) (U : (Matrix D D R)ˣ) (M : Matrix D D K) :
    (φ.mapMatrix U.val * M.transpose).transpose = M * φ.mapMatrix (flip U).val := by
  rw [transpose_mul,transpose_transpose]
  rfl


end Smith

end Holant.Channel.Filtration