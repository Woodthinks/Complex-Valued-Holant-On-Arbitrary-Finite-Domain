import Holant.ChannelFlagSpecializes

/-!
# Independent end filters in the physical cone

Unlike a gauge transformation the two end filters need not invert each
other. Their simultaneous action is a left and a right stack multiplied
into the packed operator. Transport on the second side uses transpose.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)
open Channel.Filtration
open Channel.Filtration.Physical (Input edge)

variable {W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  {k : Type} [Field k] {v : Descent.Place k}


variable [Fintype W] [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Nonempty D]

open Invariant

def deform (A : (Σ u,I u) → M D) (f : Input ℂ D I) : Input ℂ D I :=
  fun u => Change.kron (fun i => A ⟨u,i⟩) *ᵥ f u

variable (pin) (A : (Σ u,I u) → M D)

def front (c : C) := A (pin.symm (c,false))
def rear (c : C) := (A (pin.symm (c,true)))ᵀ

omit [DecidableEq W] [∀ v, DecidableEq (I v)] [DecidableEq C] [DecidableEq D]
  [Fintype D] [Nonempty D] in
theorem deform_kernel (x y : (C → D) × (C → D)) :
    (∏ v, ∏ i : I v, A ⟨v,i⟩ (Local.layout pin x v i) (Local.layout pin y v i)) =
      stack (front pin A) x.1 y.1 * stack (rear pin A) y.2 x.2 := by
  let w := fun a : C × Bool => A (pin.symm a) (separate x a) (separate y a)
  have e : (∏ a, w a) =
      stack (front pin A) x.1 y.1 * stack (rear pin A) y.2 x.2 := by
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,w,separate,Equiv.coe_fn_mk,ite_true,
      Bool.false_eq_true,ite_false,stack,Matrix.of_apply,Finset.prod_mul_distrib,mul_comm,
      front,rear,Matrix.transpose_apply]
  rw [← e,← pin.prod_comp,Fintype.prod_sigma]
  simp only [w,Equiv.symm_apply_apply]
  rfl

omit [Nonempty D] [DecidableEq D] in
theorem tensor_deform (f : Input ℂ D I) :
    Local.tensor pin (deform A f) =
      stack (front pin A) * Local.tensor pin f * stack (rear pin A) := by
  ext x y
  change (∏ v, deform A f v (Local.layout pin (x,y) v)) = _
  simp only [deform,Change.kron,Matrix.mulVec,dotProduct,Matrix.of_apply]
  rw [Fintype.prod_sum,← (Local.layout pin).sum_comp,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib,deform_kernel]
  change stack (front pin A) x w * stack (rear pin A) z y * Local.tensor pin f w z = _
  rw [mul_right_comm]

omit [Nonempty D] [DecidableEq D] in
theorem point_reverse (a : C) (E : M D) (hs : (spot D (a,true)).Allows S E) :
    (spot D (a,false)).Allows S Eᵀ := by
  have hv := (spot_dual (D := D) (a,true)).inverse.move (Channel.allows_dual hs)
  change (spot D (a,false)).Allows S (Eᵀ.submatrix id id) at hv
  rwa [Matrix.submatrix_id_id] at hv

variable {pin} {X : Input v.A D I} (d : Data v pin X)

theorem Data.filtered (h : ∀ p, (d.sites.position p).Allows d.pool (A p)) :
    Has d.pool (d.form.scale • Local.tensor pin (deform A d.sites.ket)) := by
  have hs (a : C × Bool) : (spot D a).Allows d.pool (A (pin.symm a)) := by
    have hh : (spot D (pin (pin.symm a))).Allows d.pool (A (pin.symm a)) := h _
    rwa [pin.apply_symm_apply] at hh
  have hl := stack_available d.valid (front pin A) (fun c => hs (c,false))
  have hr : Has d.pool (stack (rear pin A)) := by
    apply stack_available d.valid
    intro c
    exact point_reverse c _ (hs (c,true))
  have hm : Has d.pool (d.form.scale • Local.tensor pin d.sites.ket) :=
    (congrArg (Has d.pool) d.display).mp d.generator
  have hv := (hl.mul hm).mul hr
  rw [Matrix.mul_smul,Matrix.smul_mul,← tensor_deform] at hv
  exact hv

end Holant.Many.Restart
