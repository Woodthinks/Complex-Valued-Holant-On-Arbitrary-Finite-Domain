import Holant.ChannelSelector

/-!
# Synchronized sector transfers

Each vertex of the transfer network returns on two copies of one sector.
Summing these transfers over all labels gives an invertible corner of the
matched-pair projection. All identities are proved in ambient coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Rank

variable [Fintype X] [DecidableEq X] {F : I → Op X} {U : Op (X × X)}
variable {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
variable {A : ∀ i, Matrix X (B i) ℂ} {V : ∀ i, Op (B i × B i)}

def simultaneous (A : ∀ i, Matrix X (B i) ℂ) (V : ∀ i, Op (B i × B i)) :=
  ∑ i, expand (A i ⊗ₖ A i) (V i)

structure Synchronized (F : I → Op X) (A : ∀ i, Matrix X (B i) ℂ)
    (V : ∀ i, Op (B i × B i)) (U : Op (X × X)) : Prop where
  sectors : Resolution F
  isometry : ∀ i, (A i)ᴴ * A i = 1
  image : ∀ i, A i * (A i)ᴴ = F i
  invertible : ∀ i, IsUnit (V i)
  hermitian : ∀ i, (V i).IsHermitian
  decomposition : U = simultaneous A V

variable (h : Synchronized F A V U)

include h
omit [DecidableEq I] in
theorem Synchronized.disjoint {i j : I} (hne : i ≠ j) : (A i)ᴴ * A j = 0 := by
  have hl : (A i)ᴴ * F i = (A i)ᴴ := by
    rw [← h.image,← Matrix.mul_assoc,h.isometry,Matrix.one_mul]
  have hr : F j * A j = A j := by
    rw [← h.image,Matrix.mul_assoc,h.isometry,Matrix.mul_one]
  calc
    _ = ((A i)ᴴ * F i) * (F j * A j) := by rw [hl,hr]
    _ = 0 := by rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (F i),h.sectors.orth i j hne,
      Matrix.mul_zero,Matrix.zero_mul]

omit [DecidableEq I] in
theorem Synchronized.offdiag {i j : I} (hne : i ≠ j)
    (M : Op (B i × B i)) (N : Op (B j × B j)) :
    expand (A i ⊗ₖ A i) M * expand (A j ⊗ₖ A j) N = 0 := by
  have hz : (A i ⊗ₖ A i)ᴴ * (A j ⊗ₖ A j) = 0 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.disjoint hne,Matrix.zero_kronecker]
  rw [expand,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((A i ⊗ₖ A i)ᴴ),hz,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]

omit [DecidableEq I] in
theorem Synchronized.compose (M N : ∀ i, Op (B i × B i)) :
    simultaneous A M * simultaneous A N = simultaneous A (fun i => M i * N i) := by
  rw [simultaneous,simultaneous,simultaneous,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact expand_mul (square_isometry (h.isometry i)) _ _
  · intro j _ hji
    exact h.offdiag hji.symm _ _

omit [DecidableEq I] in
theorem Synchronized.identity :
    simultaneous A (fun _ => 1) = control F F := by
  rw [simultaneous,control]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand,Matrix.mul_one,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h.image]

omit [DecidableEq I] in
theorem Synchronized.left : control F F * U = U := by
  rw [← h.identity,h.decomposition,h.compose]
  simp only [Matrix.one_mul]

omit [DecidableEq I] in
theorem Synchronized.right : U * control F F = U := by
  rw [← h.identity,h.decomposition,h.compose]
  simp only [Matrix.mul_one]

omit [DecidableEq I] in
theorem Synchronized.through : Through (control F F) U := by
  have hp : control F F * control F F = control F F := by
    rw [← h.identity,h.compose]
    simp only [Matrix.mul_one]
  let L := simultaneous A fun i => (V i)⁻¹
  have hi : L * U = control F F := by
    rw [h.decomposition,← h.identity]
    unfold L
    rw [h.compose]
    apply congrArg (simultaneous A)
    funext i
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (h.invertible i))
  have he : corner (control F F) L * corner (control F F) U = 1 := by
    rw [corner_mul hp,Matrix.mul_assoc,h.left,hi,corner,hp,hp,add_sub_cancel]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at hd
  exact isUnit_of_mul_isUnit_right (hd.symm ▸ isUnit_one :
    IsUnit ((corner (control F F) L).det * (corner (control F F) U).det))

omit [DecidableEq I] in
theorem Synchronized.admitted {R : Submonoid (Op (X × X))}
    (hp : Selectable R (control F F)) (hu : Seen R U) :
    Admitted R (control F F) U := ⟨hp,h.left,h.right,h.through,hu⟩

end Holant.Channel.Register