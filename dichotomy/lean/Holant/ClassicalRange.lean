import Holant.ClassicalOrigin

/-!
# Recovering the range of a matrix-register marginal

Every column slice of a vector in a positive bipartite support belongs
to the range of its first marginal. A second lemma applies this to the
vectorization of a bipartite operator, including invertible local filters.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y Z U V : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]

theorem range_column {P : Op (U × V)} (hp : P.PosSemidef)
    {w : U × V → ℂ} (hw : w ∈ LinearMap.range P.mulVecLin) (v : V) :
    (fun i => w (i,v)) ∈ LinearMap.range (left P).mulVecLin := by
  classical
  obtain ⟨K,rfl⟩ := exists_choi hp
  let F := Matrix.of (fun (p : U × V) k => K k p.1 p.2)
  let A := Matrix.of (fun i (p : V × (U × V)) => K p.2 i p.1)
  have he : left (choi K) = A*Aᴴ := by
    ext i j
    simp only [left,choi,A,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  rw [he,gram_image]
  change w ∈ LinearMap.range (F*Fᴴ).mulVecLin at hw
  rw [gram_image] at hw
  obtain ⟨u,rfl⟩ := hw
  refine ⟨fun p => if p.1 = v then u p.2 else 0,?_⟩
  funext i
  simp [Matrix.mulVec,dotProduct,A,F,Fintype.sum_prod_type,mul_ite]

namespace Change

def vector (A : Op (X × Y)) : (X × X) × (Y × Y) → ℂ :=
  fun p => A (p.1.1,p.2.1) (p.1.2,p.2.2)

def slice (A : Op (X × Y)) (i j : Y) : Op X := Matrix.of fun x y => A (x,i) (y,j)

variable {P : Op ((X × X) × (Y × Y))}

theorem slice_mem (hp : P.PosSemidef) {A : Op (X × Y)}
    (ha : vector A ∈ LinearMap.range P.mulVecLin) (i j : Y) :
    flatten (slice A i j) ∈ LinearMap.range (left P).mulVecLin :=
  range_column hp ha (i,j)

theorem slice_filtered (H : Op X) (G : Op Y) (A : Op (X × Y)) (i j : Y) :
    slice ((H ⊗ₖ G) * A * (H ⊗ₖ G)) i j =
      H * (∑ a, ∑ b, (G i a * G b j) • slice A a b) * H := by
  ext x y
  simp only [slice,Matrix.of_apply,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ac_rfl

def reassociate (R : Op ((X × Y) × Z)) : Op (X × (Y × Z)) :=
  Matrix.of fun x y => R ((x.1,x.2.1),x.2.2) ((y.1,y.2.1),y.2.2)

def corner (W : Op (Y × Z)) (a b : Y) : Op Z := Matrix.of fun i j => W (a,i) (b,j)

omit [Fintype X] in
theorem rearrange (R : Op ((X × Y) × Z)) (W : Op (Y × Z)) :
    contraction (reassociate R) W =
      ∑ b, ∑ a, slice (contraction R (corner W a b)) a b := by
  ext i j
  simp only [contraction,reassociate,corner,slice,Matrix.of_apply,Matrix.sum_apply,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

/-- Vectorized matrix register of the communicating factor, with a
separate filter on the two independent positions. -/
def Communicates (R : Op ((X × Y) × Z)) (H : Op X) (G : Op Y)
    (P : Op ((X × X) × (Y × Y))) : Prop :=
  ∀ A, vector A ∈ LinearMap.range P.mulVecLin ↔
    ∃ B, (H ⊗ₖ G) * A * (H ⊗ₖ G) = contraction R B

variable {R : Op ((X × Y) × Z)} {H : Op X} {G : Op Y}

omit [Fintype Z] in
theorem lift_slice (hP : P.PosSemidef) (H : Op X) (G : Op Y)
    {A : Op (X × Y)} (hA : vector A ∈ LinearMap.range P.mulVecLin) (a b : Y) :
    ∃ B, flatten B ∈ LinearMap.range (left P).mulVecLin ∧
      slice ((H ⊗ₖ G) * A * (H ⊗ₖ G)) a b = H * B * H := by
  rw [slice_filtered]
  refine ⟨_,?_,rfl⟩
  rw [map_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  exact Submodule.smul_mem _ _ (slice_mem hP hA i j)

theorem full_left [DecidableEq X] [DecidableEq Y]
    (hP : P.PosSemidef) (h : Communicates R H G P)
    (hH : IsUnit H) (hG : IsUnit G)
    (hR : Function.Surjective (contraction (reassociate R))) :
    (left P).PosDef := by
  apply (left_pos hP).posDef_iff_isUnit.mpr
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro v
  obtain ⟨T,rfl⟩ := flatten.surjective v
  obtain ⟨W,hW⟩ := hR (H*T*H)
  have hF : IsUnit (H ⊗ₖ G) := by
    apply isUnit_iff_exists_inv.mpr
    obtain ⟨U,hu⟩ := isUnit_iff_exists_inv.mp hH
    obtain ⟨V,hv⟩ := isUnit_iff_exists_inv.mp hG
    exact ⟨U ⊗ₖ V,by rw [← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]⟩
  have each (b a : Y) : ∃ B, flatten B ∈ LinearMap.range (left P).mulVecLin ∧
      slice (contraction R (corner W a b)) a b = H * B * H := by
    obtain ⟨F,hf⟩ := hF
    let A := ↑F⁻¹ * contraction R (corner W a b) * ↑F⁻¹
    have e : (H ⊗ₖ G) * A * (H ⊗ₖ G) = contraction R (corner W a b) := by
      rw [← hf]
      simp [A,Matrix.mul_assoc]
    rw [← e]
    exact lift_slice hP H G ((h _).mpr ⟨_,e⟩) a b
  choose B hmem he using each
  have hT : (∑ b, ∑ a, B b a) = T := by
    apply hH.mul_right_inj.mp
    apply hH.mul_left_inj.mp
    rw [rearrange] at hW
    simpa only [he,Matrix.mul_sum,Matrix.sum_mul] using hW
  change flatten T ∈ LinearMap.range (left P).mulVecLin
  rw [← hT,map_sum]
  exact Submodule.sum_mem _ fun b _ => by
    rw [map_sum]
    exact Submodule.sum_mem _ fun a _ => hmem b a

end Change

end Holant.Pauli

