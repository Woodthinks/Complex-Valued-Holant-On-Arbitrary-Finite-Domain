import Holant.ClassicalWindow
import Holant.ChannelExpandTrace
import Holant.MatchedCompression
import Holant.ChannelControl

/-!
# Reading physical registers

Classical labels occupy orthogonal nonzero sectors of arbitrary ranks.
An isometry reads the controlled table as a diagonal matrix whose rows
and columns can repeat. The matched test on the original physical
bundles therefore forces the rectangularity of the label relation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y A B I J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {E : I → Op X} {F : J → Op Y}

structure Reader (E : I → Op X) (A : Type) [DecidableEq A] [Fintype A] where
  U : Matrix A X ℂ
  isometry : Uᴴ * U = 1
  label : A → I
  onto : Function.Surjective label
  read : ∀ i, expand U (E i) = Matrix.diagonal (fun a => if label a = i then 1 else 0)

namespace Reader

def pair (R : Reader E A) (T : Reader F B) :
    Reader (fun p : I × J => E p.1 ⊗ₖ F p.2) (A × B) where
  U := R.U ⊗ₖ T.U
  isometry := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,R.isometry,T.isometry,
      Matrix.one_kronecker_one]
  label p := (R.label p.1,T.label p.2)
  onto := by
    rintro ⟨i,j⟩
    obtain ⟨a,rfl⟩ := R.onto i
    obtain ⟨b,rfl⟩ := T.onto j
    exact ⟨(a,b),rfl⟩
  read := by
    rintro ⟨i,j⟩
    rw [expand_pair,R.read,T.read,Matrix.diagonal_kronecker_diagonal]
    apply congrArg Matrix.diagonal
    funext ⟨a,b⟩
    by_cases ha : R.label a = i <;> simp [ha]

omit [DecidableEq A] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem isometric_matched {R : Op (X × Y)} (h : Matched R)
    (U : Matrix A X ℂ) (V : Matrix B Y ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Matched (expand (U ⊗ₖ V) R) := by
  obtain ⟨M,rfl⟩ := h
  let W := (Vᴴ)ᵀ
  have hw : Wᴴ * W = 1 := by
    have he : Wᴴ = Vᵀ := by ext; simp [W]
    rw [he,show W = (Vᴴ)ᵀ from rfl,← Matrix.transpose_mul,hv,Matrix.transpose_one]
  have he : (Wᴴ)ᵀ = V := by ext; simp [W]
  rw [Blocks.rho,← he,expand_choi]
  exact matched_embed (V := M.kraus) ⟨M,rfl⟩ U W (by rw [hu,Matrix.one_mul])
    (by rw [hw,Matrix.one_mul])

def controlled (E : I → Op X) (F : J → Op Y) (w : I → J → ℂ) :=
  ∑ i, ∑ j, w i j • (E i ⊗ₖ F j)

omit [Fintype I] [Fintype J] in
theorem elementary (R : Reader E A) (T : Reader F B) (i : I) (j : J) (p q : A × B) :
    expand (R.U ⊗ₖ T.U) (E i ⊗ₖ F j) p q =
      if p = q then if (R.label p.1,T.label p.2) = (i,j) then 1 else 0 else 0 := by
  have he := (R.pair T).read (i,j)
  refine (congrArg (fun H : Op (A × B) => H p q) he).trans ?_
  rw [Matrix.diagonal_apply]
  rfl

theorem compressed (R : Reader E A) (T : Reader F B) (w : I → J → ℂ) (p q : A × B) :
    expand (R.U ⊗ₖ T.U) (controlled E F w) p q =
      if p = q then w (R.label p.1) (T.label p.2) else 0 := by
  simp only [controlled,expand_sum,expand_scalar,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,R.elementary T]
  by_cases he : p = q
  · simp [he,ite_and]
  simp [he]

theorem rectangular (R : Reader E A) (T : Reader F B) (w : I → J → ℂ)
    (test : ∀ i j, w i j ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ Matched (c • controlled E F w)) :
    ClassicalSum.Supported (fun i j => w i j ≠ 0) := by
  apply supported_of_rectangle
  intro i i' j j' h1 h2 h3 h4
  obtain ⟨c,hc,hm⟩ := test _ _ h1
  obtain ⟨a,rfl⟩ := R.onto i
  obtain ⟨b,rfl⟩ := R.onto i'
  obtain ⟨u,rfl⟩ := T.onto j
  obtain ⟨v,rfl⟩ := T.onto j'
  let H := expand (R.U ⊗ₖ T.U) (c • controlled E F w)
  have hd (x y) : H x y = if x = y then c * w (R.label x.1) (T.label x.2) else 0 := by
    unfold H
    rw [expand_scalar,Matrix.smul_apply,smul_eq_mul,R.compressed T]
    split <;> simp
  have ht : Matched H := isometric_matched hm _ _ R.isometry T.isometry
  have dg : Diagonal H := fun x y h => (hd x y).trans (ite_eq_right h)
  have hl := matched_minors ht dg (x := a) (x' := b) (y := u)
    (by simpa only [hd,↓reduceIte] using mul_ne_zero hc h1)
    (by simpa only [hd,↓reduceIte] using mul_ne_zero hc h2) v
  simp only [hd,↓reduceIte,h4,mul_zero] at hl
  exact mul_ne_zero (mul_ne_zero hc h2) (mul_ne_zero hc h3) hl.symm

def ofBlocks (M : Blocks X Y) (h : (left M.rho).PosDef) :
    Reader (MatchedSpace.block M) M.AB where
  U := M.L.columnsMatrixᴴ
  isometry := by
    rw [Matrix.conjTranspose_conjTranspose]
    apply h.isUnit.mul_left_inj.mp
    rw [Matrix.one_mul,M.left_rho,M.L.projection_fixes]
  label t := t.1
  onto := by
    intro i
    obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
    obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
    exact ⟨⟨i,a,b⟩,rfl⟩
  read := by
    intro i
    rw [expand,MatchedSpace.block,Matrix.conjTranspose_conjTranspose,M.L.compression]

omit [DecidableEq Y] in
theorem ofBlocksResolved (M : Blocks X Y) (h : (left M.rho).PosDef) :
    Register.Resolution (MatchedSpace.block M) where
  adj := by
    intro i
    apply Matrix.PosSemidef.isHermitian
    apply Matrix.nonneg_iff_posSemidef.mp
    apply Frame.diagonal_nonneg
    intro t
    split <;> simp
  idem := MatchedSpace.block_diag M
  orth := by
    intro i j h
    rw [MatchedSpace.block_mul,ite_eq_right h]
  nz := MatchedSpace.block_live M
  total := MatchedSpace.block_sum M h

theorem nonzero (R : Reader E A) (T : Reader F B) (w : I → J → ℂ)
    {i : I} {j : J} (h : w i j ≠ 0) : controlled E F w ≠ 0 := by
  intro hz
  obtain ⟨a,rfl⟩ := R.onto i
  obtain ⟨b,rfl⟩ := T.onto j
  have he := R.compressed T w (a,b) (a,b)
  simp [hz,expand] at he
  exact h he.symm

theorem positive (R : Reader E A) (T : Reader F B) (w : I → J → ℂ)
    (hw : ∀ i j, 0 ≤ w i j) : (controlled E F w).PosSemidef := by
  let U := R.U ⊗ₖ T.U
  have hu : Uᴴ * U = 1 := (R.pair T).isometry
  have he : expand U (controlled E F w) =
      Matrix.diagonal (fun p => w (R.label p.1) (T.label p.2)) := by
    ext p q
    rw [Matrix.diagonal_apply]
    exact R.compressed T w p q
  have hp : (expand U (controlled E F w)).PosSemidef := by
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun p => hw _ _)
  have hr := expand_pos Uᴴ hp
  rw [expand_comp,hu,expand,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one] at hr
  exact hr

def Pass (C : Op (X × Y)) :=
  C.PosSemidef → C ≠ 0 → ∃ c : ℂ, c ≠ 0 ∧ Matched (c • C)

theorem support (R : Reader E A) (T : Reader F B) (w : I → J → ℂ)
    (hw : ∀ i j, 0 ≤ w i j) (test : Pass (controlled E F w)) :
    ClassicalSum.Supported (fun i j => w i j ≠ 0) :=
  R.rectangular T _ fun _ _ he => test (R.positive T _ hw) (R.nonzero T _ he)


end Reader

end Holant.Pauli

