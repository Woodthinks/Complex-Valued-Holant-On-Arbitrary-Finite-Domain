import Holant.ChannelFlagChartSupport
import Holant.ChannelFlagPhases

/-!
# Frame and scalar invariance of local support and moment tests
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Holant.Channel.Filtration
open Finset Matrix
open scoped Classical

namespace Local
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {p : I → D → D} {f : Data ℂ I D}

theorem Uniform.scalar (hf : Uniform p f) (z : ℂ) : Uniform p (z • f) := by
  intro i Z hZ
  have he := congrArg (star z * z * ·) (hf i Z hZ)
  rw [pairing,mul_zero,mul_sum] at he
  rw [pairing,← he]
  refine sum_congr rfl fun x _ => ?_
  rw [action_smul,adj,adj,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

end Local
namespace Physical
variable {W C D : Type} {I : W → Type} [Fintype D] [DecidableEq D]
    [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {pin : (Σ u,I u) ≃ C × Bool} {p : C → D → D}
    {g : Group ℂ C D} {a f d : Input ℂ D I}

omit [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)] in
theorem at_unitary (pin : (Σ u,I u) ≃ C × Bool)
    (hg : ∀ c,Triangular.dot (g c) = 1) (u : W) (i : I u) :
    Triangular.dot (atVertex pin g u i) = 1 := by
  unfold atVertex
  split
  · let A := g (edge pin u i)
    have he : A.inv = A.valᴴ := by
      calc
        _ = A.inv * Triangular.dot A := by rw [hg,Matrix.mul_one]
        _ = _ := by rw [Triangular.dot,← mul_assoc,A.inv_val,one_mul]
    change A.invᵀ * A.invᵀᴴ = 1
    have h : A.invᵀᴴ = A.valᵀ := by rw [he]; ext; simp
    rw [h,← Matrix.transpose_mul,A.val_inv,Matrix.transpose_one]
  exact hg _

theorem Multiple.uniform (h : Multiple pin p a d (Many.Local.act pin g f))
    (hl : ∀ u t,a u t ≠ 0) (hg : Respects p g) (hu : ∀ c,Triangular.dot (g c) = 1)
    (u : W) (t : I u → D)
    (hf : Local.Uniform (fun i => p (edge pin u i))
      (Local.part (fun i => p (edge pin u i)) t (f u))) :
    Local.Uniform (fun i => p (edge pin u i))
      (Local.part (fun i => p (edge pin u i)) t (d u)) := by
  let q := fun i => p (edge pin u i)
  have e : Local.part q t (d u) =
      (a u t)⁻¹ • Local.part q t (Many.Local.act pin g f u) := by
    funext x
    rw [Pi.smul_apply,smul_eq_mul,Local.part,Local.part,h]
    split
    next he =>
      change kind pin p u x = t at he
      rw [he,inv_mul_cancel_left₀ (hl u t)]
    rw [mul_zero]
  have hb := at_respects pin p hg u
  have ht := hf.transport hb (at_unitary pin hu u)
  rw [Local.part_action (p := q) (A := Local.plain (atVertex pin g u))
    (fun i => (hb i).1),at_action] at ht
  rw [e]
  exact ht.scalar _

theorem Multiple.determined (h : Multiple pin p a d (Many.Local.act pin g f))
    (hl : ∀ u t,a u t ≠ 0) (hg : Respects p g) (u : W)
    (hf : Local.Determined (fun i => p (edge pin u i)) (f u)) :
    Local.Determined (fun i => p (edge pin u i)) (d u) := by
  have he (x : I u → D) (hx : d u x ≠ 0) : Supported pin p f u (kind pin p u x) := by
    have hw : Many.Local.act pin g f u x ≠ 0 := by rw [h]; exact mul_ne_zero (hl _ _) hx
    exact source_row hg hw
  intro i x y hx hy e
  obtain ⟨x',hx',ex⟩ := he x hx
  obtain ⟨y',hy',ey⟩ := he y hy
  exact (congrFun ex i).symm.trans ((hf i x' y' hx' hy' (fun j hj =>
    (congrFun ex j).trans ((e j hj).trans (congrFun ey j).symm))).trans (congrFun ey i))

end Physical
end Holant.Channel.Filtration
