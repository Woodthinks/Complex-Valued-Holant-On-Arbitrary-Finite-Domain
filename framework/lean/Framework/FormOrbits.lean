import Framework.TransportForms

/-! Two embeddings are orthogonally conjugate exactly when their transpose laws are conjugate by the normalizer of the original list. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
noncomputable section
namespace Holant.Framework.Forms
open Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
variable {A B N X Y : Mat D} {L : Set (Mat D)}

def Equivalent (L : Set (Mat D)) (A B : Mat D) :=
  ∃ O : Mat D, Oᵀ*O=1 ∧ view O (view A L)=view B L

def SameOrbit (L : Set (Mat D)) (f g : Mat D → Mat D) :=
  ∃ N : Mat D, Normalizes L N ∧ ∀ X ∈ L, g (conjugate N X)=conjugate N (f X)

theorem natural (m : Metric B) (u : IsUnit N) (k : N*X=Y*N) :
    N*adj (pull B N) X=adj B Y*N := by
  have p := congrArg Matrix.transpose k
  rw [transpose_mul,transpose_mul] at p
  have e := (m.transported u).rule X
  rw [pull,← Matrix.mul_assoc Xᵀ,← Matrix.mul_assoc Xᵀ,p,Matrix.mul_assoc Nᵀ Yᵀ,← m.rule Y] at e
  simp only [Matrix.mul_assoc] at e
  apply m.unit.mul_left_cancel
  apply (tr u).mul_left_cancel
  simpa only [pull,Matrix.mul_assoc] using e

theorem standard_adjoint (X : Mat D) : adj 1 X=Xᵀ :=
  standard.equation.mpr (by rw [Matrix.one_mul,Matrix.mul_one])

theorem transpose (u : IsUnit A) (k : A*X=Y*A) :
    A*adj (gram A) X=Yᵀ*A := by
  have p := natural standard u k
  rwa [pull,Matrix.mul_one,standard_adjoint] at p

theorem transpose_stable (u : IsUnit A) :
    (∀ Y ∈ view A L, Yᵀ ∈ view A L) ↔ ∀ X ∈ L, adj (gram A) X ∈ L := by
  constructor
  · intro h X p
    have k := (outer u X).symm
    obtain ⟨Z,z,t⟩ := h _ ⟨X,p,k⟩
    rwa [u.mul_left_cancel ((transpose u k).trans t.symm)]
  rintro h Y ⟨X,p,k⟩
  exact ⟨_,h X p,transpose u k⟩

theorem orbit_pull (m : Metric B) (n : Normalizes L N) (f : Mat D → Mat D) :
    (∀ X ∈ L, adj B (conjugate N X)=conjugate N (f X)) ↔
    (∀ X ∈ L, adj (pull B N) X=f X) := by
  constructor
  · intro h X x
    apply n.unit.mul_left_cancel
    rw [natural m n.unit (outer n.unit X).symm,h X x,outer n.unit]
  intro h X x
  apply n.unit.mul_right_cancel
  rw [outer n.unit,← natural m n.unit (outer n.unit X).symm,h X x]

theorem orbits (u : IsUnit A) (v : IsUnit B) :
    Equivalent L A B ↔ SameOrbit L (adj (gram A)) (adj (gram B)) := by
  constructor
  · rintro ⟨O,q,e⟩
    have o := isUnit_of_mul_isUnit_right (q.symm ▸ isUnit_one : IsUnit (Oᵀ*O))
    let N := B⁻¹*(O*A)
    have n : Normalizes L N := by
      refine ⟨(isUnit_nonsing_inv_iff.mpr v).mul (o.mul u),?_⟩
      rw [show N=B⁻¹*(O*A) from rfl,compose (o.mul u),compose u,e,undo v]
    refine ⟨N,n,(orbit_pull (basis v) n _).mpr fun X _ => ?_⟩
    rw [← gram_mul,show B*N=O*A by
      unfold N;rw [← Matrix.mul_assoc,right v,Matrix.one_mul],gram_mul,
      show gram O=1 from q,pull,Matrix.mul_one]
    rfl
  rintro ⟨N,n,t⟩
  obtain ⟨S,s,e⟩ := transitive ((basis v).transported n.unit) (basis u)
    ((orbit_pull (basis v) n _).mp t)
  have w : gram A=gram (B*(N*S)) := by rw [gram_mul,pull_comp,e]
  obtain ⟨O,q,h⟩ := equal_gram u w
  refine ⟨O,q,?_⟩
  have k := n.mul s.normalizes
  rw [← compose u,h,compose k.unit,k.list]

end Holant.Framework.Forms
