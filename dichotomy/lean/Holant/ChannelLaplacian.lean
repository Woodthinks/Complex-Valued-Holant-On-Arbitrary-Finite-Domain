import Holant.ChannelNested

/-!
# Commutator Laplacian

The kernel of the Laplacian consists precisely of matrices commuting
with every coefficient. The polynomial projection onto this kernel
preserves any invariant linear subspace. One auxiliary wire implements
the Laplacian by two commutators and an ordinary partial trace.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

section Linear
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An algebraic kernel projection. Its residual lies in the range,
and the projected point stays inside each stable subspace containing x. -/
theorem project_kernel (L : V →ₗ[ℂ] V) (h : ∀ x, L (L x) = 0 → L x = 0) (x : V) :
    ∃ y, L y = 0 ∧ (∃ z, x - y = L z) ∧
      ∀ T : Submodule ℂ V, (∀ a ∈ T, L a ∈ T) → x ∈ T → y ∈ T := by
  let T : Submodule ℂ V :=
    { carrier := {a | ∀ U : Submodule ℂ V, (∀ b ∈ U, L b ∈ U) → x ∈ U → a ∈ U}
      zero_mem' := fun U _ _ => U.zero_mem
      add_mem' := fun ha hb U hu hx => U.add_mem (ha U hu hx) (hb U hu hx)
      smul_mem' := fun c _ ha U hu hx => U.smul_mem c (ha U hu hx) }
  have hx : x ∈ T := fun _ _ h => h
  have hs : ∀ a ∈ T, L a ∈ T := fun a ha U hu h => hu a (ha U hu h)
  let W := T.map L
  have hw : ∀ a ∈ W, L a ∈ W := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,hs u hu,rfl⟩
  let F : W →ₗ[ℂ] W := L.restrict hw
  have hi : Function.Injective F := by
    intro a b he
    obtain ⟨u,_,hu⟩ := a.property
    obtain ⟨v,_,hv⟩ := b.property
    have hh : L a.val = L b.val := congrArg Subtype.val he
    have hg : L (L (u-v)) = 0 := by rw [map_sub,hu,hv,map_sub,hh,sub_self]
    apply Subtype.ext
    simpa only [map_sub,hu,hv,sub_eq_zero] using h (u-v) hg
  obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective hi ⟨L x,x,hx,rfl⟩
  obtain ⟨u,hu,he⟩ := a.property
  have hk : L a.val = L x := congrArg Subtype.val ha
  refine ⟨x - a.val,by rw [map_sub,hk,sub_self],⟨u,by rw [sub_sub_cancel,he]⟩,?_⟩
  exact T.sub_mem hx (he ▸ hs u hu)

end Linear

variable [Fintype X] [Fintype Y]

def laplacian (H : Op (X × Y)) : Op X →ₗ[ℂ] Op X :=
  ∑ i, ∑ j, (ad (block H i j)ᴴ).comp (ad (block H i j))

theorem laplacian_apply (H : Op (X × Y)) (A : Op X) :
    laplacian H A = ∑ i, ∑ j, ad (block H i j)ᴴ (ad (block H i j) A) := by
  simp only [laplacian,LinearMap.sum_apply,LinearMap.comp_apply]

theorem laplacian_inner (H : Op (X × Y)) (A B : Op X) :
    trace (Aᴴ * laplacian H B) =
      ∑ i, ∑ j, trace ((ad (block H i j) A)ᴴ * ad (block H i j) B) := by
  rw [laplacian_apply]
  simp only [Matrix.mul_sum,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ad_inner,Matrix.conjTranspose_conjTranspose]

theorem laplacian_slide (H : Op (X × Y)) (A B : Op X) :
    trace (Aᴴ * laplacian H B) = trace ((laplacian H A)ᴴ * B) := by
  rw [laplacian_inner,laplacian_apply]
  simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ad_inner]

theorem laplacian_kernel (H : Op (X × Y)) (A : Op X) :
    laplacian H A = 0 ↔ ∀ i j, ad (block H i j) A = 0 := by
  constructor
  · intro ha i j
    have he := laplacian_inner H A A
    rw [ha,Matrix.mul_zero,Matrix.trace_zero] at he
    have hp (u v : Y) := Matrix.posSemidef_conjTranspose_mul_self (ad (block H u v) A)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => Finset.sum_nonneg
      (fun v _ => (hp u v).trace_nonneg))).mp he.symm i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ =>
      (hp i v).trace_nonneg)).mp hi j (Finset.mem_univ _)
    exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hj
  · intro ha
    simp only [laplacian_apply,ha,map_zero,Finset.sum_const_zero]

theorem laplacian_reduced (H : Op (X × Y)) (A : Op X)
    (h : laplacian H (laplacian H A) = 0) : laplacian H A = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [← laplacian_slide,h,Matrix.mul_zero,Matrix.trace_zero]

theorem laplacian_star {H : Op (X × Y)} (h : Hᴴ = H) (A : Op X) :
    (laplacian H A)ᴴ = laplacian H Aᴴ := by
  have hs (i j : Y) : (block H i j)ᴴ = block H j i := by rw [← block_star,h]
  rw [laplacian_apply,laplacian_apply]
  simp only [Matrix.conjTranspose_sum,ad_star,
    map_neg,neg_neg,hs]
  exact Finset.sum_comm

theorem laplacian_closed [DecidableEq Y] (H : Op (X × Y)) (A : Op X) :
    left (ad Hᴴ (ad H (A ⊗ₖ (1 : Op Y)))) = laplacian H A := by
  rw [block_left,ad_def,laplacian_apply]
  simp only [block_sub,block_mul,block_star,block_ad_local,Finset.sum_sub_distrib]
  simp only [ad_def,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (block H j i)ᴴ * (block H j i * A - A * block H j i))]

theorem laplacian_tangent [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    {R : TypedReturns β} {H : Op (X × Y)} {A : Op X}
    (hh : H ∈ R.lie (τX.pair τY)) (ha : A ∈ R.lie τX) : laplacian H A ∈ R.lie τX := by
  rw [← laplacian_closed]
  exact R.close (tangent_ad (R.lie_adj hh) (tangent_ad hh (R.onLeft τY ha)))

end Holant.Channel.Mixing