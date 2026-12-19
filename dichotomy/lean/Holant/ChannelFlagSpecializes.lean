import Holant.ChannelFlagRecursive
import Holant.ChannelFlagExtendBasis

/-!
# Specialization to the rotated chart

Place the common product scalar on vertices. In the active bases the
padded tensor is exactly a simultaneous edge change of the balanced
operator, including both legs of a loop. Consequently each packed
equation of the original complex lift holds on this rotated tensor.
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


omit [DecidableEq W] [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem tensor_scaled (pin : (Σ u,I u) ≃ C × Bool) (f : Input ℂ D I) (c : W → ℂ) :
    Local.tensor pin (fun u => c u • f u) = (∏ u,c u) • Local.tensor pin f := by
  ext x y
  simp only [Local.tensor,Matrix.of_apply,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Matrix.smul_apply]

namespace Data

variable {X : Input v.A D I} (d : Data v pin X)
  (Q : ∀ p, Rot (d.sites.Kept p))

theorem display : d.op = d.form.scale • Local.tensor pin d.sites.ket := by
  ext x y
  exact d.form.split (separate (x,y))

theorem padded (h : d.sites.Paired Q) (c : W → ℂ) (hc : ∏ u,c u = d.form.scale) :
    Local.tensor pin (d.sites.pad (fun u => c u • d.sites.read Q u)) ∈ orbit d.op := by
  obtain ⟨g,hg⟩ := d.sites.ambient_read pin rfl (fun _ => rfl) Q h
  refine ⟨g,?_⟩
  have he : d.sites.pad (fun u => c u • d.sites.read Q u) =
      fun u => c u • d.sites.pad (d.sites.read Q) u := by
    funext u
    rw [← d.sites.code_pad,← d.sites.code_pad,Matrix.mulVec_smul]
  rw [he,tensor_scaled,← hg,Local.tensor_act,hc]
  refine (congrArg (Many.act g) d.display).trans ?_
  unfold Many.act
  rw [Matrix.mul_smul,Matrix.smul_mul]

theorem specializes (h : d.sites.Paired Q) (c : W → ℂ) (hc : ∏ u,c u = d.form.scale) :
    Packed.Specializes (Physical.pack pin (Descent.complexify v X))
      (Physical.pack pin (d.sites.pad (fun u => c u • d.sites.read Q u))) := by
  have he := Packed.Specializes.of_limit
    (limit_trans d.limit (subset_closure (d.padded Q h c hc)))
  rwa [Packed.ofOperator_tensor,Packed.ofOperator_tensor] at he

end Data

end Holant.Many.Restart