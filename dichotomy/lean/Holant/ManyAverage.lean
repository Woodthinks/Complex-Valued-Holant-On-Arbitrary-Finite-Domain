import Holant.ManySheet
import Holant.ManyOverlap
import Holant.OrbitMoments

/-! Averaging over the independent edge unitaries. All integrals are
taken entrywise. The invariant part of a family on the sheets is determined
by the finitely many ways of closing the sheets by permutations. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many

open Invariant
open Gauge Matrix MeasureTheory Moments
open scoped ComplexOrder

variable {C D S : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]

abbrev SheetHull (C S D : Type) [Fintype C] [Fintype S] [DecidableEq D] :=
  hull (sheet D (A := C) (S := S))

theorem zero_of_traces {A : M (Words C S D)} (hA : A ∈ SheetHull C S D)
    (h : ∀ g : C → Equiv.Perm S, trace (A * sheet D g⁻¹) = 0) :
    A = 0 := by
  have he (B : M (Words C S D)) (hB : B ∈ SheetHull C S D) : trace (A * star B) = 0 := by
    unfold SheetHull hull at hB
    induction hB using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      rw [← sheet_inv,h]
    | zero => simp
    | add _ _ _ _ a b => rw [star_add,mul_add,trace_add,a,b,add_zero]
    | smul c _ _ a => rw [star_smul,Matrix.mul_smul,trace_smul,a,smul_zero]
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp (he A hA)

def sample (t : S → Op C D) (g : Compact C D) :=
  stack (fun s => turn g (t s))

omit [DecidableEq S] in
theorem sample_cont (t : S → Op C D) (x y : Words C S D) :
    Continuous (fun g => sample t g x y) := by
  exact continuous_finsetProd _ fun i _ => (turn_cont (t i)).matrix_elem (x i) (y i)

theorem sample_left (t : S → Op C D) (u g : Compact C D) :
    sample t (u*g) * power S (fun a => (u a).val) =
      power S (fun a => (u a).val) * sample t g := by
  have hu : star (power S (fun a => (u a).val)) * power S (fun a => (u a).val) = 1 :=
    (power_unit u).1
  unfold sample
  simp only [turn_mul]
  rw [body_turn u, mul_assoc, hu,mul_one]

variable [CompactSpace (Rot D)] [MeasurableSpace (Compact C D)] [BorelSpace (Compact C D)]
  (μ : Measure (Compact C D)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]

def averaged (t : S → Op C D) : M (Words C S D) :=
  Matrix.of (fun x y => ∫ g, sample t g x y ∂μ)

set_option maxHeartbeats 600000 in
theorem averaged_mem (t : S → Op C D) : averaged μ t ∈ SheetHull C S D := by
  apply power_commutant
  intro u
  let W := power S (fun a => (u a).val)
  ext x y
  change (W * averaged μ t) x y = (averaged μ t * W) x y
  calc
    _ = ∫ g, (W * sample t g) x y ∂μ := by
      simp only [Matrix.mul_apply,averaged,Matrix.of_apply]
      rw [integral_finsetSum _ (fun z _ => (integ (sample_cont t z y)).const_mul _)]
      simp only [integral_const_mul]
    _ = ∫ g, (sample t (u*g) * W) x y ∂μ := by
      exact integral_congr_ae (.of_forall fun g => congrArg (fun A : M (Words C S D) => A x y)
        (sample_left t u g).symm)
    _ = ∫ g, (sample t g * W) x y ∂μ :=
      integral_mul_left_eq_self (fun g => (sample t g * W) x y) u
    _ = _ := by
      simp only [Matrix.mul_apply,averaged,Matrix.of_apply]
      rw [integral_finsetSum _ (fun z _ => (integ (sample_cont t x z)).mul_const _)]
      simp only [integral_mul_const]

omit [μ.IsMulLeftInvariant] in
theorem averaged_close (t : S → Op C D) (σ : C → Equiv.Perm S) :
    trace (averaged μ t * sheet D σ⁻¹) = ∫ _ : Compact C D, close σ t ∂μ := by
  rw [trace_sheet]
  simp only [averaged,Matrix.of_apply]
  rw [← integral_finsetSum _ (fun x _ => integ (sample_cont t x (shuffle σ x)))]
  exact integral_congr_ae (.of_forall fun u => close_invariant σ u t)

theorem averaged_eq (t r : S → Op C D)
    (h : ∀ σ, close σ t = close σ r) : averaged μ t = averaged μ r := by
  apply sub_eq_zero.mp
  apply zero_of_traces ((SheetHull C S D).sub_mem (averaged_mem μ t) (averaged_mem μ r))
  intro σ
  rw [sub_mul,trace_sub,averaged_close,averaged_close,h,sub_self]

theorem averaged_zero (t : S → Op C D) (h : ∀ σ, close σ t = 0) : averaged μ t = 0 := by
  apply zero_of_traces (averaged_mem μ t)
  intro σ
  rw [averaged_close,h,integral_zero]

omit [DecidableEq D] in
theorem overlap_stack (r t : S → Op C D) :
    ∏ s, pair (r s) (t s) =
      ∑ x : Words C S D, ∑ y : Words C S D, star (stack r x y) * stack t x y := by
  simp only [pair,Fintype.prod_sum,Finset.prod_mul_distrib,stack,Matrix.of_apply,star_prod]

omit [μ.IsMulLeftInvariant] in
theorem integrated_overlap (r t : S → Op C D) :
    (∫ u, ∏ s, overlap (r s) (t s) u ∂μ) =
    ∑ x : Words C S D, ∑ y : Words C S D, star (stack r x y) * averaged μ t x y := by
  simp only [overlap,overlap_stack]
  change (∫ u, ∑ x : Words C S D, ∑ y : Words C S D, star (stack r x y) * sample t u x y ∂μ) = _
  have he (x y : Words C S D) : Integrable (fun u => star (stack r x y) * sample t u x y) μ :=
    (integ (sample_cont t x y)).const_mul _
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => he x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => he x y)]
  simp only [integral_const_mul,averaged,Matrix.of_apply]

end Holant.Many
