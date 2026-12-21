import Framework.AdjointSpace

/-! Conjugation by an invertible matrix realizing a list permutation. The existence test is a second determinant on a linear space. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D] {L : Set (Mat D)}
variable {N : Mat D} (p : Equiv.Perm L)

def normalizer : Submodule ℂ (Mat D) where
  carrier := {A | ∀ X : L, A*X.val=(p X).val*A}
  zero_mem' := fun _ => by rw [Matrix.mul_zero,Matrix.zero_mul]
  add_mem' := fun {A B} f g X => by rw [Matrix.mul_add,Matrix.add_mul,f X,g X]
  smul_mem' := fun z _ f X => by rw [Matrix.mul_smul,Matrix.smul_mul,f X]

variable {p}

theorem acts (u : IsUnit N) (m : N ∈ normalizer p) (X : L) :
    conjugate N X.val=(p X).val := by
  apply u.mul_right_cancel
  rw [outer u]
  exact m X

theorem normalizes (u : IsUnit N) (m : N ∈ normalizer p) : Normalizes L N := by
  refine ⟨u,Set.ext fun X => ?_⟩
  constructor
  · rintro ⟨Y,y,k⟩
    have h := u.mul_right_cancel (k.symm.trans (m ⟨Y,y⟩))
    rw [h]
    exact (p _).property
  intro x
  obtain ⟨Y,t⟩ := p.surjective ⟨X,x⟩
  refine ⟨Y,Y.property,?_⟩
  have k := m Y
  rw [t] at k
  exact k

theorem permutation (n : Normalizes L N) :
    ∃ p : Equiv.Perm L, N ∈ normalizer p := by
  have u := n.unit
  have a (X : L) : conjugate N X.val ∈ L := by
    apply Set.Subset.trans (Set.Subset.refl _) n.list.subset
    exact ⟨_,X.property,(outer u X).symm⟩
  let P : L → L := fun X => ⟨_,a X⟩
  have b : Function.Bijective P := by
    constructor
    · intro X Y e
      have k : conjugate N X.val=conjugate N Y.val := congrArg Subtype.val e
      apply Subtype.ext
      apply u.mul_left_cancel
      rw [← outer u X.val,← outer u Y.val,k]
    rintro ⟨X,x⟩
    rw [← n.list] at x
    obtain ⟨Y,y,t⟩ := x
    exact ⟨⟨Y,y⟩,Subtype.ext (u.mul_right_cancel ((outer u Y).trans t))⟩
  exact ⟨Equiv.ofBijective P b,fun X => (outer u X).symm⟩

theorem admissible (p : Equiv.Perm L) : polynomial (normalizer p)≠0 ↔
    ∃ N : Mat D, Normalizes L N ∧ ∀ X : L, conjugate N X.val=(p X).val := by
  rw [test]
  constructor
  · rintro ⟨N,m,u⟩
    exact ⟨_,normalizes u m,acts u m⟩
  rintro ⟨N,n,h⟩
  exact ⟨N,fun X => by rw [← h,outer n.unit],n.unit⟩

end Holant.Framework.Forms
