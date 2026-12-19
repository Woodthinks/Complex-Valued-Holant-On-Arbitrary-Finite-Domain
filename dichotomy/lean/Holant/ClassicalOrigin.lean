import Holant.ClassicalAnchor

/-!
# The identity block of a matched support on a matrix wire

A product in the support with fixed right factor, unique up to left scale,
picks out a one-dimensional left summand. For the vectorized identity the
associated orthogonal projection is normalized trace.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix
open scoped MatrixOrder ComplexOrder

variable {X U Y I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype U] [Fintype Y] [DecidableEq I]

/-- Uniqueness of the left factor on a single right-facing slice. -/
def UniqueLeft (R : Op (U × Y)) (v : U → ℂ) (w : Y → ℂ) :=
  ∀ u, Contains R u w → ∃ c : ℂ, u = c • v

theorem frame_ne (F : Frame U I) (s : I) : F.vec s ≠ 0 := by
  intro he
  have h := F.orth s s
  simp [he] at h

theorem frame_unique (F : Frame U I) {s t : I} {v : U → ℂ} {a b : ℂ}
    (hs : F.vec s = a • v) (ht : F.vec t = b • v) (hv : v ≠ 0) : s = t := by
  have ha : a ≠ 0 := fun h => frame_ne F s (by rw [hs,h,zero_smul])
  have hb : b ≠ 0 := fun h => frame_ne F t (by rw [ht,h,zero_smul])
  by_contra hn
  have he := F.orth s t
  simp only [hn,↓reduceIte,hs,ht,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at he
  exact mul_ne_zero hb
    (mul_ne_zero (star_ne_zero.mpr ha) (dotProduct_star_self_eq_zero.not.mpr hv)) he

namespace MatchedSpace

theorem singleton_block (M : Blocks U Y) {v : U → ℂ} {w : Y → ℂ}
    (h : Contains M.rho v w) (hu : UniqueLeft M.rho v w) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ (i : Fin M.n) (s : M.AB) (a : ℂ),
      block M i = M.L.unit s s ∧ M.L.vec s = a • v := by
  obtain ⟨i,hi⟩ := anchor M h hv hw
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
  obtain ⟨c,hc⟩ := hu _ (hi a b)
  refine ⟨i,⟨i,a,b⟩,c,block_single M _ rfl ?_,hc⟩
  rintro ⟨j,d,e⟩ ht
  change j = i at ht
  subst j
  obtain ⟨c',hc'⟩ := hu _ (hi d e)
  exact frame_unique M.L hc' hc hv

end MatchedSpace

def flatten : Op X ≃ₗ[ℂ] ((X × X) → ℂ) where
  toFun A p := A p.1 p.2
  invFun v := Matrix.of (fun i j => v (i,j))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matrixProject (P : Op (X × X)) : Op X →ₗ[ℂ] Op X :=
  flatten.symm.toLinearMap.comp (P.mulVecLin.comp flatten.toLinearMap)

omit [DecidableEq X] [Nonempty X] in
theorem project_vector (P : Op (X × X)) (A : Op X) :
    flatten (matrixProject P A) = P *ᵥ flatten A := rfl

omit [Nonempty X] in
theorem trace_vector (A : Op X) : star (flatten (1 : Op X)) ⬝ᵥ flatten A = trace A := by
  change (∑ p : X × X, star ((1 : Op X) p.1 p.2) * A p.1 p.2) = _
  simp [Fintype.sum_prod_type,Matrix.one_apply,Matrix.trace,Matrix.diag_apply]

omit [Nonempty X] in
theorem projected_identity (F : Frame (X × X) I) (s : I) {c : ℂ}
    (h : F.vec s = c • flatten (1 : Op X)) (A : Op X) :
    matrixProject (F.unit s s) A = (trace A / (Fintype.card X : ℂ)) • (1 : Op X) := by
  have hn := F.orth s s
  simp only [↓reduceIte,h,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    trace_vector,Matrix.trace_one] at hn
  have hi : c * star c = (Fintype.card X : ℂ)⁻¹ := by
    rw [← mul_assoc] at hn
    exact eq_inv_of_mul_eq_one_left hn
  apply flatten.injective
  rw [project_vector,map_smul,Frame.unit,Matrix.vecMulVec_mulVec,h,star_smul,smul_dotProduct,
    smul_eq_mul,trace_vector]
  funext p
  simp only [Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  change (c * flatten (1 : Op X) p) * (star c * trace A) = _
  rw [← hi]
  ac_rfl

namespace MatchedSpace

variable (M : Blocks (X × X) Y)

omit [Nonempty X] in
theorem complete (h : (left M.rho).PosDef) (A : Op X) :
    (∑ i, matrixProject (block M i) A) = A := by
  apply flatten.injective
  rw [map_sum]
  simp only [project_vector,← Matrix.sum_mulVec,block_sum M h,Matrix.one_mulVec]

omit [Nonempty X] [DecidableEq X] in
theorem active_block (i : Fin M.n) : ∃ A, matrixProject (block M i) A ≠ 0 := by
  by_contra! he
  apply block_live M i
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨A,rfl⟩ := flatten.surjective v
  rw [← project_vector,he,map_zero,Matrix.zero_mulVec]

omit [Nonempty X] in
/-- Explicit splitting with a designated label at the identity. -/
def split [Zero (Fin M.n)] (h : (left M.rho).PosDef)
    (hs : ∀ A : Op X, matrixProject (block M 0) A =
      (trace A / (Fintype.card X : ℂ)) • (1 : Op X)) :
    Splitting X (Fin M.n) where
  proj i := matrixProject (block M i)
  cover := complete M h
  idem := by
    intro i A
    apply flatten.injective
    rw [project_vector,project_vector,Matrix.mulVec_mulVec,block_diag]
  disjoint := by
    intro i j hij A
    apply flatten.injective
    simp only [project_vector,Matrix.mulVec_mulVec,block_mul,hij,↓reduceIte,
      Matrix.zero_mulVec,map_zero]
  live := active_block M
  scalar := hs

/-- The matched-state hypotheses determining the physical center projections.
The selected zero label names the identity line. -/
theorem origin {R : Op ((X × X) × Y)} {w : Y → ℂ} (hm : Matched R)
    (hd : (left R).PosDef) (hw : w ≠ 0)
    (he : Contains R (flatten (1 : Op X)) w) (hu : UniqueLeft R (flatten (1 : Op X)) w) :
    ∃ (N : Blocks (X × X) Y) (_ : Zero (Fin N.n)), N.rho = R ∧
      ∃ P : Splitting X (Fin N.n), ∀ i, P.proj i = matrixProject (block N i) := by
  obtain ⟨N,rfl⟩ := hm
  have hone : flatten (1 : Op X) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨i,s,c,hi,hc⟩ := singleton_block N he hu hone hw
  let z : Zero (Fin N.n) := ⟨i⟩
  have hs (A : Op X) : matrixProject (block N 0) A =
      (trace A / (Fintype.card X : ℂ)) • (1 : Op X) := by
    change matrixProject (block N i) A = _
    rw [hi]
    exact projected_identity N.L s hc A
  exact ⟨N,z,rfl,split N hd hs,fun _ => rfl⟩

end MatchedSpace

end Holant.Pauli

