import Holant.ChannelFlagSemilinear
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Trace.Basic

/-!
# Descending an invariant flag by the field trace

Scaling a vector before taking its trace ensures that one prescribed
coordinate remains nonzero, even when the extension degree is divisible
by the characteristic. Every conjugate has the same height.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers

variable {L : Type} [Field L]


variable [Algebra K L]

def traced (K : Type) [Field K] [Algebra K L] (a : L) (v : D → L) : D → K :=
  fun i => Algebra.trace K L (a * v i)

theorem traced_repr (b : Axis K D) (a : L) (v : D → L) (i : D) :
    b.repr (traced K a v) i =
      Algebra.trace K L (a * (pushed (algebraMap K L) b).repr v i) := by
  rw [← row,← row,matrix_pushed,mul_sum,map_sum]
  refine sum_congr rfl fun j _ => ?_
  change (matrix b).val i j * Algebra.trace K L (a*v j) =
    Algebra.trace K L (a * (algebraMap K L ((matrix b).val i j) * v j))
  rw [mul_left_comm,← Algebra.smul_def,map_smul,smul_eq_mul]

variable [Finite L] [FiniteDimensional K L]

omit [Fintype D] [DecidableEq D] in
theorem traced_sum (a : L) (v : D → L) :
    coords (algebraMap K L) (traced K a v) =
      ∑ σ : L ≃ₐ[K] L, coords σ.toRingEquiv.toRingHom (a • v) := by
  funext i
  simp only [coords,traced,trace_eq_sum_automorphisms,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

variable {x : Flag L (D → L)}

omit [Fintype D] [DecidableEq D] [Finite L] [FiniteDimensional K L] in
theorem height_fixed (h : ∀ σ : L ≃ₐ[K] L, twist σ.toRingEquiv x = x)
    (σ : L ≃ₐ[K] L) (v : D → L) :
    x.ht (coords σ.toRingEquiv.toRingHom v) = x.ht v :=
  by simpa only [h] using twist_coord σ.toRingEquiv x v

omit [Fintype D] [DecidableEq D] in
theorem traced_lower (h : ∀ σ : L ≃ₐ[K] L, twist σ.toRingEquiv x = x)
    (a : L) (v : D → L) :
    x.ht (coords (algebraMap K L) (traced K a v)) ≤ x.ht v := by
  rw [traced_sum]
  apply x.sum_le _ _ (x.zero_le v)
  exact fun σ _ => (height_fixed h σ _).trans_le (x.smul _ _)

theorem descend (h : ∀ σ : L ≃ₐ[K] L, twist σ.toRingEquiv x = x)
    {b : Axis K D} (hb : Adapted (restrictFlag (algebraMap K L) x) b) :
    Adapted x (pushed (algebraMap K L) b) := by
  intro v i hi
  obtain ⟨t,ht⟩ := Algebra.trace_surjective K L 1
  let a := t / (pushed (algebraMap K L) b).repr v i
  have e : b.repr (traced K a v) i ≠ 0 := by
    rw [traced_repr,show a * _ = t from div_mul_cancel₀ _ hi,ht]
    exact one_ne_zero
  rw [pushed_apply]
  exact (hb _ i e).trans (traced_lower h a v)


end Powers

end Packed

end Holant.Channel.Filtration