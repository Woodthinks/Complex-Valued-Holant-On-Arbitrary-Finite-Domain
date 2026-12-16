import Holant.ChannelAmbient

/-!
# Label recovery using only the original wires

A four-index rearrangement changes a pair of conjugate isometries into
two ordinary isometries. This makes every step of label recovery commute
with restriction to the marginal support. The three polynomial hulls in
`Compression.label_recovery` concern actual matrices on the original space.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Corners Interpolation
open scoped Kronecker

omit [Fintype X] [Fintype Y] in
theorem expand_pair (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (R : Op Z) (S : Op L) :
    expand (A ⊗ₖ B) (R ⊗ₖ S) = expand A R ⊗ₖ expand B S := by
  rw [expand, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  rfl

omit [Fintype Z] in
theorem square_isometry [DecidableEq Z] {A : Matrix X Z ℂ} (h : Aᴴ * A = 1) :
    (A ⊗ₖ A)ᴴ * (A ⊗ₖ A) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]

omit [Fintype X] in
theorem shuffle_expand (A : Matrix X Z ℂ) (M : Op (Z × Z)) :
    shuffle (expand (paired A A) M) = expand (A ⊗ₖ A) (shuffle M) := by
  ext ⟨a,c⟩ ⟨b,d⟩
  let e : (Z × Z) × (Z × Z) ≃ (Z × Z) × (Z × Z) :=
    ⟨fun p => ((p.2.2,p.1.1),(p.2.1,p.1.2)),fun q => ((q.1.2,q.2.2),(q.2.1,q.1.1)),
      fun _ => rfl,fun _ => rfl⟩
  simp only [shuffle,Matrix.of_apply,expand,Matrix.mul_apply,Finset.sum_mul,← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun ⟨⟨i,j⟩,⟨k,l⟩⟩ => ?_
  simp only [e,Equiv.coe_fn_mk,paired,Matrix.kronecker_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,star_mul,star_star]
  ring

omit [Fintype X] in
theorem unshuffle_expand (A : Matrix X Z ℂ) (M : Op (Z × Z)) :
    unshuffle (expand (A ⊗ₖ A) M) = expand (paired A A) (unshuffle M) := by
  have he := shuffle_expand A (unshuffle M)
  rw [shuffle_unshuffle] at he
  rw [← he, unshuffle_shuffle]

omit [Fintype X] in
theorem regular_expand (A : Matrix X Z ℂ) (p : X × X) :
    Regular (fun x => pack (expand A (pack.symm x)) p) := by
  change Regular (fun x : Z × Z → ℂ => (A * pack.symm x * Aᴴ) p.1 p.2)
  simp only [Matrix.mul_apply]
  exact Regular.sum fun j =>
    (Regular.sum fun i => (Regular.const _).mul (Regular.var (i,j))).mul (Regular.const _)

variable [DecidableEq X] [DecidableEq Z] {A : Matrix X Z ℂ}

theorem expand_hull (ha : Aᴴ * A = 1) {M N : Op Z} (hm : pack M ∈ hull (positivePowers N)) :
    pack (expand A M) ∈ hull (positivePowers (expand A N)) := by
  have he : ∀ x ∈ positivePowers N, pack (expand A (pack.symm x)) ∈
      hull (positivePowers (expand A N)) := by
    rintro _ ⟨n,rfl⟩
    rw [LinearEquiv.symm_apply_apply]
    exact subset_hull _ ⟨n,congrArg pack (expand_pow ha N n)⟩
  have hp := hull_substitution (f := fun x => pack (expand A (pack.symm x)))
    (regular_expand A) he hm
  simpa only [LinearEquiv.symm_apply_apply] using hp

variable [DecidableEq Y] [DecidableEq L]
variable {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem Compression.label_recovery (c : Compression V W A B) {I : Labels}
    (C : Chart (fixed c.active) (sigma W) I) :
    ∃ E O Q : Op (X × X),
      pack E ∈ hull (positivePowers (returnMatrix V)) ∧
      pack O ∈ hull (positivePowers (E * Eᴴ)) ∧
      pack Q ∈ hull (positivePowers (shuffle O * shuffle O)) ∧
      Q = ∑ i, expand A (C.central i) ⊗ₖ expand A (C.central i) ∧
      unshuffle Q = expand (paired A A) C.register := by
  let F := paired A A
  have hf : Fᴴ * F = 1 := paired_isometry c.first
  refine ⟨expand F (matrixAt pack (expectation c.active)), expand F C.orthogonal,
    expand (A ⊗ₖ A) C.equalLabels,?_,?_,?_,?_,unshuffle_expand A C.equalLabels⟩
  · rw [c.matrix_eq]
    exact expand_hull hf (expectation_hull c.active)
  · rw [expand_star,expand_mul hf]
    exact expand_hull hf C.orthogonal_hull
  · rw [show F = paired A A from rfl,shuffle_expand,expand_mul (square_isometry c.first)]
    exact expand_hull (square_isometry c.first) C.equalLabels_hull
  · simp only [Chart.equalLabels,Chart.pair,expand_sum,expand_pair]

end Holant.Channel