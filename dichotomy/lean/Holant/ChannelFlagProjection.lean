import Holant.ManyBalance

/-!
# Orthogonal projection and support specialization

A projection attaining the norm of the original operator fixes it.
If the projection already fixes one end of a physical edge, applying it
at the other end is a limit of paired invertible changes of basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset
open scoped Classical

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {T U : Many.Op C D}

section Matrix
variable {X : Type} [Fintype X] {M Q : Gauge.M X}

theorem projected_left (hq : Qᴴ = Q) (he : Q * Q = Q) :
    pair M (Q * M) = (normSq (Q * M) : ℂ) := by
  rw [← pair_self,pair_eq,pair_eq,Matrix.conjTranspose_mul,hq,
    Matrix.mul_assoc,← Matrix.mul_assoc Q,he]

theorem projected_right (hq : Qᴴ = Q) (he : Q * Q = Q) :
    pair M (M * Q) = (normSq (M * Q) : ℂ) := by
  rw [← pair_self,pair_eq,pair_eq,Matrix.conjTranspose_mul,hq,
    Matrix.mul_assoc,Matrix.trace_mul_comm Q]
  simp only [Matrix.mul_assoc,he]

theorem fixed_of_norm (M N : Gauge.M X) (h : pair M N = (normSq N : ℂ))
    (hn : normSq M ≤ normSq N) : N = M := by
  have he := pair_re M N
  rw [h,Complex.ofReal_re] at he
  apply sub_eq_zero.mp
  apply (norm_zero _).mp
  exact le_antisymm (by linarith) (norm_nonneg _)

theorem fixed_of_pair (M N : Gauge.M X) (h : pair M N = (normSq N : ℂ))
    (hp : pair M N = pair M M) : N = M :=
  fixed_of_norm _ _ h (Complex.ofReal_injective ((pair_self M).symm.trans (hp.symm.trans h))).le

end Matrix

section Edge

variable {P : Gauge.M D}

def scale (P : Gauge.M D) (z : ℂ) : Gauge.M D := P + z • (1 - P)

theorem scale_pair (hp : P * P = P) {z : ℂ} (hz : z ≠ 0) :
    scale P z * scale P z⁻¹ = 1 := by
  have he : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  rw [scale,scale,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hp,
    Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,smul_zero,add_zero,
    Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,hp,sub_self,smul_zero,zero_add,
    Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,mul_inv_cancel₀ hz,one_smul]
  abel

omit [Fintype D] in
theorem scale_slot (a : C) (P : Gauge.M D) (z : ℂ) :
    slot a (scale P z) = scale (slot a P) z := by
  change localMap a (P + z • (1-P)) = _
  rw [map_add,map_smul,map_sub,show localMap a (1 : Gauge.M D) = 1 from slot_one a]
  rfl

theorem approach (T : Many.Op C D) (f : ℂ → Many.Op C D) (h : Continuous f)
    (he : ∀ z : ℂ, z ≠ 0 → f z ∈ orbit T) : f 0 ∈ closure (orbit T) := by
  have h₀ : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by
    rw [closure_compl_singleton]
    exact Set.mem_univ _
  have hs : ({0}ᶜ : Set ℂ) ⊆ f ⁻¹' closure (orbit T) :=
    fun z hz => subset_closure (he z hz)
  exact closure_minimal hs (isClosed_closure.preimage h) h₀

theorem approach_right (a : C) (hp : P * P = P) (h : slot a P * T = T) :
    T * slot a P ∈ closure (orbit T) := by
  have hn : (1 - slot a P) * T = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,h,sub_self]
  have he (z : ℂ) (hz : z ≠ 0) : T * scale (slot a P) z ∈ orbit T := by
    have hm := local_group a (mul_eq_one_comm.mp (scale_pair hp hz)) T
    rw [scale_slot,scale_slot,scale,Matrix.add_mul,h,Matrix.smul_mul,hn,smul_zero,add_zero] at hm
    exact hm
  simpa only [scale,zero_smul,add_zero] using approach T (fun z => T * scale (slot a P) z)
    (continuous_const.mul (continuous_const.add (continuous_id'.smul continuous_const))) he

theorem approach_left (a : C) (hp : P * P = P) (h : T * slot a P = T) :
    slot a P * T ∈ closure (orbit T) := by
  have hn : T * (1 - slot a P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,h,sub_self]
  have he (z : ℂ) (hz : z ≠ 0) : scale (slot a P) z * T ∈ orbit T := by
    have hm := local_group a (scale_pair hp hz) T
    rw [scale_slot,scale_slot,Matrix.mul_assoc,show scale (slot a P) z⁻¹ = slot a P + z⁻¹ • (1 - slot a P) from rfl,Matrix.mul_add,h,
      Matrix.mul_smul,hn,smul_zero,add_zero] at hm
    exact hm
  simpa only [scale,zero_smul,add_zero] using approach T (fun z => scale (slot a P) z * T)
    ((continuous_const.add (continuous_id'.smul continuous_const)).mul continuous_const) he

end Edge

end Holant.Many.Restart