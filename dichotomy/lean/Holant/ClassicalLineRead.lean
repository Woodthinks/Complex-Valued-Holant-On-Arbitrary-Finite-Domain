import Holant.ClassicalStage
import Holant.ClassicalComparison

/-!
# Reading complete line systems without spectator factors

The normalized vectorizations supply the reader intrinsically.
Applying a positive test on the physical positions consequently gives
a matched diagonal realization of the exact table indexed by line labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Projective

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype G] [AddCommGroup G] [DecidableEq G] (T : Projective X G)

omit [Nonempty X] [DecidableEq G] in
theorem orthogonal {g h : G} (hg : g ≠ h) : trace ((T.U g)ᴴ * T.U h) = 0 := by
  obtain ⟨c,hc,he⟩ := T.closed g (h-g)
  rw [add_sub_cancel] at he
  have hx := congrArg (fun A => trace ((T.U g)ᴴ * A)) he
  simp only [← Matrix.mul_assoc,T.unit,Matrix.one_mul,T.off _ (sub_ne_zero.mpr hg.symm),
    Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at hx
  exact (mul_eq_zero.mp hx.symm).resolve_left hc

def scale (X : Type) [Fintype X] : ℂ := (Real.sqrt (Fintype.card X) : ℂ)⁻¹

omit [Nonempty X] [DecidableEq X] in
theorem scale_sq : scale X * star (scale X) = (Fintype.card X : ℂ)⁻¹ := by
  unfold scale
  rw [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,← pow_two,← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

def readerFrame : Frame (X × X) G where
  vec i := scale X • pack (T.U i)
  orth i j := by
    have hs : star (scale X • pack (T.U i)) = star (scale X) • star (pack (T.U i)) := by
      ext p
      simp
    rw [hs,smul_dotProduct,dotProduct_smul,pack_trace,smul_eq_mul,smul_eq_mul,
      ← mul_assoc,mul_comm (star _),scale_sq]
    split
    next he => rw [he,T.unit,Matrix.trace_one,inv_mul_cancel₀ (Splitting.card_ne (X := X))]
    next he => rw [T.orthogonal he,mul_zero]

theorem line_unit (g : G) : T.lineProjector g = T.readerFrame.unit g g := by
  ext x y
  rw [lineProjector,Frame.unit_apply,Matrix.smul_apply,outer,Matrix.vecMulVec_apply,
    Pi.star_apply,smul_eq_mul,← scale_sq]
  simp only [readerFrame,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

theorem complete_columns :
    T.readerFrame.columnsMatrix * T.readerFrame.columnsMatrixᴴ = 1 := by
  apply (Matrix.mul_eq_one_comm_of_card_eq (X × X) G ℂ (by rw [Fintype.card_prod,T.cardinality,pow_two])).mpr
  exact T.readerFrame.isometry

def lineReader : Reader T.lineProjector G where
  U := T.readerFrame.columnsMatrixᴴ
  isometry := by rw [Matrix.conjTranspose_conjTranspose,T.complete_columns]
  label := id
  onto := Function.surjective_id
  read i := by
    have he : T.lineProjector i =
        T.readerFrame.diagonal (fun a => if id a = i then 1 else 0) := by
      rw [T.line_unit,Frame.diagonal]
      simp
    rw [expand,Matrix.conjTranspose_conjTranspose,he,Frame.compression]

theorem line_resolution : Register.Resolution T.lineProjector where
  adj i := by rw [T.line_unit,Frame.unit_star]
  idem i := by rw [T.line_unit,Frame.unit_mul,ite_eq_left rfl]
  orth i j h := by rw [T.line_unit,T.line_unit,Frame.unit_mul,ite_eq_right h]
  nz i := by
    intro h
    have he := T.readerFrame.unit_trace i i
    rw [← T.line_unit,h,Matrix.trace_zero,ite_eq_left rfl] at he
    exact zero_ne_one he
  total := by
    have he := T.complete_columns
    rw [Frame.projector,Frame.diagonal] at he
    simpa only [Pi.one_apply,one_smul,← T.line_unit] using he

end Projective

namespace Reader

variable {X Y I J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : I → Op X} {F : J → Op Y}

theorem tested (R : Reader E I) (T : Reader F J)
    (hR : ∀ i, R.label i = i) (hT : ∀ j, T.label j = j)
    (w : I → J → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (test : Pass (controlled E F (fun i j => w i j))) : Tested w := by
  intro i j he
  let W := controlled E F (fun i j => w i j)
  obtain ⟨c,hc,hm⟩ := test (R.positive T _ (fun a b => Complex.nonneg_iff.mpr ⟨hw a b,rfl⟩))
    (R.nonzero T _ (Complex.ofReal_ne_zero.mpr he))
  let H := expand (R.U ⊗ₖ T.U) (c • W)
  have hd (x y) : H x y = if x = y then c * (w x.1 x.2 : ℂ) else 0 := by
    unfold H W
    rw [expand_scalar,Matrix.smul_apply,smul_eq_mul,R.compressed T,hR,hT]
    split <;> simp
  exact ⟨H,c,hc,isometric_matched hm _ _ R.isometry T.isometry,
    fun x y h => (hd x y).trans (ite_eq_right h),
    fun a b => (hd (a,b) (a,b)).trans (ite_eq_left rfl)⟩

end Reader

end Holant.Pauli

