import Holant.ClassicalRouteSelectedNative
import Holant.ClassicalRouteSlotReduction
import Holant.MachineTransitionBond
import Holant.ClassicalLiftUnit

/-! A live arithmetic column of the actual primal pair supplies an
integral normalized coefficient and its reciprocal. The supported
inverse is determined by the same column. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Pauli.Slot.Toral
open scoped Classical ComplexOrder

variable {X Y X' Y' K : Type} [Field K] {v : Descent.Place K}

theorem Along.submatrix {M : Matrix X Y ℂ} {R : Matrix X Y K} (h : Oracle.Chart.Transfer.Along v M R)
    (p : X' → X) (q : Y' → Y) : Oracle.Chart.Transfer.Along v (M.submatrix p q) (R.submatrix p q) := by
  obtain ⟨A,rfl,rfl⟩ := h
  exact ⟨A.submatrix p q,rfl,rfl⟩

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty X]

omit [Nonempty X] in
/-- A readable reciprocal is the same reciprocal produced by the
common-place lift of the selected primal column. -/
theorem Along.reciprocal_matches {M N : Matrix X X ℂ} {R S T : Matrix X X K}
    (primal : Along v M R) (dual : Along v N S)
    (pair : M * N = 1) (computed : T * R = 1) : Along v N T := by
  have product := primal.mul dual
  rw [pair] at product
  have right : R * S = 1 := product.functional Along.one
  have eq : S = T := by
    calc
      S = (T * R) * S := by rw [computed,Matrix.one_mul]
      _ = T := by rw [Matrix.mul_assoc,right,Matrix.mul_one]
  rwa [eq] at dual

theorem Along.projective_pair_of_aligned_read {M : Matrix X Y ℂ} (e : X ≃ Y) (prop : Proportional M)
    {c : ℂ} {R : Matrix X X K} (read : Oracle.Chart.Transfer.Along v ((c • M).submatrix id e) R) (live : R.det ≠ 0) :
    ∃ s : ℂ, ∃ Q : Matrix Y X K, s ≠ 0 ∧
      Oracle.Chart.Transfer.Along v ((normFactor (s • M))⁻¹ • (s • M)) (R.submatrix id e.symm) ∧
      Oracle.Chart.Transfer.Along v (s • M)ᴴ Q := by
  have hc : c ≠ 0 := by
    intro hc
    obtain ⟨A,hA,hR⟩ := read
    have zero : A = 0 := by
      apply Matrix.ext
      intro a b
      apply Subtype.ext
      have h := congrFun (congrFun hA a) b
      simpa [hc] using h
    subst A
    have h : R = 0 := by rw [← hR,Matrix.map_zero _ (map_zero _)]
    exact live (by rw [h,Matrix.det_zero])
  have hf : normFactor M ≠ 0 := prop.factor.1.ne'
  let B := (c * normFactor M)⁻¹ • Mᴴ
  have right : (c • M) * B = 1 := by
    unfold B
    rw [Matrix.smul_mul,Matrix.mul_smul,prop.factor.2.1,smul_smul,smul_smul]
    suffices hc' : c * ((c * normFactor M)⁻¹ * normFactor M) = 1 by
      simp only [mul_assoc,hc',one_smul]
    field_simp [hc,hf]
  have left : B * (c • M) = 1 := by
    unfold B
    rw [Matrix.smul_mul,Matrix.mul_smul,prop.factor.2.2,smul_smul,smul_smul]
    have h : (c * normFactor M)⁻¹ * (c * normFactor M) = 1 := inv_mul_cancel₀ (mul_ne_zero hc hf)
    simp only [mul_assoc,h,one_smul]
  have aligned : ((c • M).submatrix id e) * (B.submatrix e id) = 1 := by
    change ((c • M).submatrix (Equiv.refl X) e) * (B.submatrix e (Equiv.refl X)) = 1
    rw [Matrix.submatrix_mul_equiv _ _ _ _ _,right,Matrix.submatrix_one_equiv]
  obtain ⟨Q,readDual,_,_⟩ := read.reciprocal_of_det aligned live
  let s := star ((c * normFactor M)⁻¹)
  have hs : s ≠ 0 := star_ne_zero.mpr (inv_ne_zero (mul_ne_zero hc hf))
  have dual : (s • M)ᴴ = B := by
    rw [Matrix.conjTranspose_smul,show star s = (c * normFactor M)⁻¹ from star_star _]
  have factor := (prop.scale hs).factor
  have normalized : ((normFactor (s • M))⁻¹ • (s • M)) * (s • M)ᴴ = 1 := by
    rw [Matrix.smul_mul,factor.2.1,smul_smul,inv_mul_cancel₀ factor.1.ne',one_smul]
  have primal : (normFactor (s • M))⁻¹ • (s • M) = c • M := by
    calc
      _ = ((normFactor (s • M))⁻¹ • (s • M)) * ((s • M)ᴴ * (c • M)) := by
        rw [dual,left,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,normalized,Matrix.one_mul]
  have readP := read.submatrix id e.symm
  have readQ := readDual.submatrix e.symm id
  have undoP : ((c • M).submatrix id e).submatrix id e.symm = c • M := by
    ext a b
    simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  have undoQ : (B.submatrix e id).submatrix e.symm id = B := by
    ext a b
    simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
  rw [undoP,← primal] at readP
  rw [undoQ,← dual] at readQ
  exact ⟨s,Q.submatrix e.symm id,hs,readP,readQ⟩

end Holant.Oracle.Chart.Transfer

namespace Holant.Oracle.Transfer

open Matrix ClassicalSum.Cycle.Transition

variable {X B K : Type} [Fintype X] [DecidableEq X] [Field K]

theorem Columns.det_of_live_column {F : Matrix (X × X) B K} {M N : Matrix X X K}
    (h : Columns F M) (pure : Pure 1 1 M N) {z : B} (live : ketColumn F z ≠ 0) :
    (ketColumn F z).det ≠ 0 := by
  obtain ⟨c,hc,eq,_,_⟩ := column_pure pure h live
  rw [eq,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (left_ne_zero_of_mul (by
    rw [← Matrix.det_mul,pure.right,Matrix.det_one]
    exact one_ne_zero))

end Holant.Oracle.Transfer

namespace Holant.Pauli.Change.Paired

open Matrix Oracle.Chart.Transfer Oracle.Transfer Slot.Toral
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)] [Field K]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j) {v : Descent.Place K}

theorem projective_lifts_of_live_column (hp : Proportional Q.W) {a : ℂ}
    {R : Matrix (D i × D i) (complement (D := D) (i := i) (j := j)) K}
    (read : Oracle.Chart.Transfer.Along v (a • Q.primalPair) R) (z : complement (D := D) (i := i) (j := j))
    (live : (ketColumn R z).det ≠ 0) :
    ∃ c : ℂ, ∃ N', c ≠ 0 ∧
      Oracle.Chart.Transfer.Along v ((normFactor (c • Q.W))⁻¹ • (c • Q.W)) ((ketColumn R z).submatrix id Q.align.symm) ∧
      Oracle.Chart.Transfer.Along v (c • Q.W)ᴴ N' := by
  obtain ⟨U,hU,hR⟩ := read
  let column : Matrix (D i) (D i) v.A := Matrix.of fun p q => U (p,q) z
  have primal : column.map v.A.subtype = ((a * Q.v z) • Q.W).submatrix id Q.align := by
    ext p q
    have h := congrFun (congrFun hU (p,q)) z
    change v.A.subtype (U (p,q) z) = a * Q.primalPair (p,q) z at h
    change v.A.subtype (U (p,q) z) = (a * Q.v z) * Q.W p (Q.align q)
    rw [h,Q.primalPair_factor]
    change a * (Q.W p (Q.align q) * Q.v z) = (a * Q.v z) * Q.W p (Q.align q)
    ring
  have hcol : column.map v.reduce = ketColumn R z := by
    ext p q
    exact congrFun (congrFun hR (p,q)) z
  exact Along.projective_pair_of_aligned_read Q.align hp ⟨column,primal,hcol⟩ live

theorem projective_lifts_of_columns (hp : Proportional Q.W) {a : ℂ}
    {R : Matrix (D i × D i) (complement (D := D) (i := i) (j := j)) K}
    (read : Oracle.Chart.Transfer.Along v (a • Q.primalPair) R) {M N : Matrix (D i) (D i) K}
    (cols : Columns R M) (pure : ClassicalSum.Cycle.Transition.Pure 1 1 M N)
    (z : complement (D := D) (i := i) (j := j)) (live : ketColumn R z ≠ 0) :
    ∃ c : ℂ, ∃ N', c ≠ 0 ∧
      Oracle.Chart.Transfer.Along v ((normFactor (c • Q.W))⁻¹ • (c • Q.W)) ((ketColumn R z).submatrix id Q.align.symm) ∧
      Oracle.Chart.Transfer.Along v (c • Q.W)ᴴ N' :=
  Q.projective_lifts_of_live_column hp read z (cols.det_of_live_column pure live)

end Holant.Pauli.Change.Paired
