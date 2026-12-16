import Holant.ChannelLaplacian

/-!
# Projection onto simultaneous invariants on a pair of wires

A single auxiliary bundle acts on both wires. Its Laplacian acts
separately on each matrix coefficient of the remaining bundle. The
kernel projection preserves the interaction, the swap tests and every
coefficient subspace stable under the total commutator actions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}
variable {ι : Type} {β : ι → Type} {τX : Tag β X} {τY : Tag β Y} {τZ : Tag β Z} {τW : Tag β W}

variable [Fintype X] [Fintype Y] [Fintype Z]

theorem laplacian_trace (H : Op (X × Y)) (A : Op X) : trace (laplacian H A) = 0 := by
  simp only [laplacian_apply, Matrix.trace_sum,ad_trace,Finset.sum_const_zero]

theorem projected_hermitian {H : Op (X × Y)} (hh : Hᴴ = H) {A B : Op X}
    (ha : Aᴴ = A) (hb : laplacian H B = 0)
    (he : ∃ D, A - B = laplacian H D) : Bᴴ = B := by
  obtain ⟨D,hd⟩ := he
  have hd' := congrArg Matrix.conjTranspose hd
  rw [Matrix.conjTranspose_sub,ha,laplacian_star hh] at hd'
  have hv : laplacian H (D - Dᴴ) = Bᴴ - B := by
    rw [map_sub,← hd,← hd']; abel
  apply sub_eq_zero.mp
  rw [← hv]
  apply laplacian_reduced
  rw [hv,map_sub,← laplacian_star hh,hb,Matrix.conjTranspose_zero,sub_self]

variable [DecidableEq Z]

omit [Fintype Y] in
theorem local_ad_block (A : Op X) (M : Op (X × Z)) (i j : Z) :
    block (ad (A ⊗ₖ (1 : Op Z)) M) i j = ad A (block M i j) := by
  rw [ad_swap]
  change -block (ad M (A ⊗ₖ (1 : Op Z))) i j = _
  rw [block_ad_local,← ad_swap]

theorem laplacian_block (H : Op (X × Y)) (M : Op (X × Z)) (i j : Z) :
    block (laplacian (firstThird Z H) M) i j = laplacian H (block M i j) := by
  simp only [laplacian_apply,firstThird_block,block_sum,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,local_ad_block]

theorem laplacian_left (H : Op (X × Y)) (M : Op (X × Z)) :
    left (laplacian (firstThird Z H) M) = laplacian H (left M) := by
  simp only [block_left,laplacian_block,map_sum]

theorem laplacian_right (H : Op (X × Y)) (M : Op (X × Z)) :
    right (laplacian (firstThird Z H) M) = 0 := by
  ext i j
  rw [block_right,laplacian_block,laplacian_trace,Matrix.zero_apply]

theorem projected_left {H : Op (X × Y)} {A B : Op (X × Z)}
    (ha : left A = 0) (hb : laplacian (firstThird Z H) B = 0)
    (he : ∃ D, A - B = laplacian (firstThird Z H) D) : left B = 0 := by
  obtain ⟨D,hd⟩ := he
  have hv := congrArg left hd
  rw [left_sub,ha,zero_sub,laplacian_left] at hv
  have hz : laplacian H (left B) = 0 := by rw [← laplacian_left,hb]; ext; simp [left]
  apply neg_eq_zero.mp
  rw [hv]
  apply laplacian_reduced
  rw [← hv,map_neg,hz,neg_zero]

theorem projected_right {H : Op (X × Y)} {A B : Op (X × Z)}
    (ha : right A = 0) (he : ∃ D, A - B = laplacian (firstThird Z H) D) : right B = 0 := by
  obtain ⟨D,hd⟩ := he
  have hv := congrArg right hd
  rwa [right_sub,ha,zero_sub,laplacian_right,neg_eq_zero] at hv

def blockIn (Z : Type) (T : Submodule ℂ (Op X)) : Submodule ℂ (Op (X × Z)) where
  carrier := {M | ∀ i j, block M i j ∈ T}
  zero_mem' := fun _ _ => T.zero_mem
  add_mem' := fun ha hb i j => T.add_mem (ha i j) (hb i j)
  smul_mem' := fun c _ ha i j => T.smul_mem c (ha i j)

variable [DecidableEq X]

def both (H : Op (X × Y)) := firstThird X H + lastTwo X H

omit [Fintype X] [Fintype Y] in
theorem both_block (H : Op (X × Y)) (i j : Y) : block (both H) i j = total (block H i j) := rfl

omit [Fintype X] [Fintype Y] in
theorem both_star {H : Op (X × Y)} (hh : Hᴴ = H) : (both H)ᴴ = both H := by
  apply block_ext
  intro i j
  rw [block_star,both_block,both_block,total_adjoint,← block_star,hh]

omit [Fintype X] [Fintype Z] [Fintype Y] [DecidableEq X] in
theorem firstThird_adjoint {H : Op (X × Y)} (hh : Hᴴ = H) :
    (firstThird Z H)ᴴ = firstThird Z H := by
  apply block_ext
  intro i j
  rw [block_star,firstThird_block,firstThird_block,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← block_star,hh]

theorem laplacian_swap (H : Op (X × Y)) (A : Op (X × X)) :
    swapTest (laplacian (both H) A) = 0 := by
  simp only [laplacian_apply,both_block,total_adjoint,map_sum,swap_ad,Finset.sum_const_zero]

def Stable (H : Op (X × Y)) (T : Submodule ℂ (Op (X × X))) :=
  ∀ i j, ∀ A ∈ T, ad (total (block H i j)) A ∈ T

theorem laplacian_stable {H : Op (X × Y)} (hh : Hᴴ = H)
    {T : Submodule ℂ (Op (X × X))} (ht : Stable H T)
    {A : Op (X × X)} (ha : A ∈ T) : laplacian (both H) A ∈ T := by
  rw [laplacian_apply]
  refine T.sum_mem fun i _ => T.sum_mem fun j _ => ?_
  rw [both_block,total_adjoint,← block_star,hh]
  exact ht j i _ (ht i j _ ha)

theorem laplacian_block_stable {H : Op (X × Y)} (hh : Hᴴ = H)
    {T : Submodule ℂ (Op (X × X))} (ht : Stable H T)
    {A : Op ((X × X) × Z)} (ha : A ∈ blockIn Z T) :
    laplacian (firstThird Z (both H)) A ∈ blockIn Z T := by
  intro i j
  rw [laplacian_block]
  exact laplacian_stable hh ht (ha i j)

variable [DecidableEq Y] {H : Op (X × Y)} {R : TypedReturns β}

theorem harmonic_projection [Nonempty Y] (h : Interaction R τX τY H)
    {M : Op ((X × X) × Z)} (hm : Interaction R (τX.pair τX) τZ M) :
    ∃ N : Op ((X × X) × Z), Interaction R (τX.pair τX) τZ N ∧
      (∀ i j, swapTest (block N i j) = swapTest (block M i j)) ∧
      (∀ i j k l, ad (total (block H i j)) (block N k l) = 0) ∧
      ∀ T, Stable H T → M ∈ blockIn Z T → N ∈ blockIn Z T := by
  let U := firstThird Z (both H)
  have ht : both H ∈ R.lie ((τX.pair τX).pair τY) :=
    (R.lie _).add_mem (tangent_firstThird τX h.infinitesimal) (tangent_lastTwo τX h.infinitesimal)
  have hu : U ∈ R.lie (((τX.pair τX).pair τZ).pair τY) := tangent_firstThird τZ ht
  obtain ⟨N,hN,he,hs⟩ := project_kernel (laplacian U) (laplacian_reduced U) M
  have huv : Uᴴ = U := firstThird_adjoint (both_star h.hermitian)
  refine ⟨N,⟨hs _ (fun _ ha => laplacian_tangent hu ha) hm.infinitesimal,
    projected_hermitian huv hm.hermitian hN he,projected_left hm.first hN he,
    projected_right hm.second he⟩,?_,?_,?_⟩
  · intro i j
    obtain ⟨D,hd⟩ := he
    have hv := congrArg (fun A => swapTest (block A i j)) hd
    simp only [block_sub,U,laplacian_block,map_sub,laplacian_swap,sub_eq_zero] at hv
    exact hv.symm
  · intro i j k l
    have hz : laplacian (both H) (block N k l) = 0 := by
      rw [← laplacian_block,show firstThird Z (both H) = U from rfl,hN]
      rfl
    exact (laplacian_kernel _ _).mp hz i j
  · intro T ht hM
    exact hs _ (fun _ hA => laplacian_block_stable h.hermitian ht hA) hM

end Holant.Channel.Mixing