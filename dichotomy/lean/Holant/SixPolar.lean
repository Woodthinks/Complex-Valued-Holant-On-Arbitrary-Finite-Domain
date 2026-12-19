import Holant.MatchedMarginal

/-! The polarized ordinary test on one label. A permutation of the
six contracted indices implements the identity, including singular overlaps. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y I J K : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype K]

omit [Fintype X] [Fintype Y] in
theorem sum_kron (U : I → Op X) (V : Op Y) : (∑ i, U i) ⊗ₖ V = ∑ i, U i ⊗ₖ V := by
  ext
  simp [Matrix.sum_apply,sum_mul]

omit [Fintype X] [Fintype Y] in
theorem kron_sum (U : Op X) (V : I → Op Y) : U ⊗ₖ (∑ i, V i) = ∑ i, U ⊗ₖ V i := by
  ext
  simp [Matrix.sum_apply,mul_sum]

def ProductLaw (A : I × I → Op X) : Prop :=
  ∃ (k : Op I) (z : ℂ) (B : I → I → Op X),
    (∀ i, trace (A i) = k i.2 i.1 * z) ∧
    ∀ i j, A i * A j = k i.2 j.1 • B i.1 j.2

def together (A : I × I → Op X) (B : I × I → Op Y) :=
  ∑ i, A i ⊗ₖ B i

abbrev Triples (I : Type) := (I × I) × (I × I) × (I × I)

def interchange (I : Type) : Triples I ≃ Triples I where
  toFun
    | ((s,t),(u,v),(w,z)) => ((s,v),(w,t),(u,z))
  invFun
    | ((s,t),(u,v),(w,z)) => ((s,v),(w,t),(u,z))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem permute {Z : Type} [AddCommMonoid Z]
    (f g : I × I → I × I → I × I → Z)
    (h : ∀ (s t u v w z : I), f (s,t) (u,v) (w,z) = g (s,v) (w,t) (u,z)) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ i, ∑ j, ∑ k, g i j k := by
  let q (p : Triples I) := g p.1 p.2.1 p.2.2
  have he := Equiv.sum_comp (interchange I) q
  simp only [Fintype.sum_prod_type (α₁ := I × I)] at he
  refine Eq.trans ?_ he
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  apply sum_congr rfl
  rintro ⟨w,z⟩ _
  exact h s t u v w z

theorem polar {A : I × I → Op X} {B : I × I → Op Y}
    (ha : ProductLaw A) (hb : ProductLaw B) : Passes (together A B) := by
  obtain ⟨p,r,U,h₁,h₂⟩ := ha
  obtain ⟨q,t,V,h₃,h₄⟩ := hb
  rw [passes_iff]
  simp only [together,left_sum,right_sum,left_tensor,right_tensor,sum_kron,kron_sum,
    Matrix.mul_sum,Matrix.sum_mul]
  apply permute
  intro s i u v w z
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,h₁,h₂,h₃,h₄,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  congr 1
  ring

end Holant.Six
