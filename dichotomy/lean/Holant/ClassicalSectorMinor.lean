import Holant.ClassicalSectorBasis

/-!
# Rank one on the rows of a controlled nonnegative table

Compress the supported labels to a repeated diagonal. Each live pair
of rows sharing a live column has vanishing two-by-two minors. This
form of the result tolerates inactive physical subspaces on both sides.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A B X Y I J : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq A] [DecidableEq B] in
theorem corner_pass {U : Matrix A X ℂ} {V : Matrix B Y ℂ} {R : Op (X × Y)}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (test : Reader.Pass (expand (U ⊗ₖ V) R)) :
    Reader.Pass R := by
  intro hp hn
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have hl : expand (U ⊗ₖ V) R ≠ 0 := by
    intro hz
    apply hn
    rw [← expand_pull hi R,hz,expand,Matrix.mul_zero,Matrix.zero_mul]
  obtain ⟨c,hc,M,he⟩ := test (expand_pos _ hp) hl
  rw [← expand_scalar] at he
  obtain ⟨N,hN,_⟩ := Inside.restricted M hu hv he
  exact ⟨_,hc,N,hN⟩

variable {E : I → Op A} {F : J → Op B}

omit [DecidableEq A] [DecidableEq B] in
theorem diagonal_table (U : Basis E) (V : Basis F) (w : I → J → ℂ) :
    expand (U.U ⊗ₖ V.U) (Reader.controlled U.shade V.shade w) =
      Reader.controlled E F w := by
  simp only [Reader.controlled,expand_sum,expand_scalar,expand_pair,U.indicator,V.indicator]

theorem minors (h : Sectors E) (k : Sectors F) {w : I → J → ℂ}
    (hp : ∀ i j, 0 ≤ w i j) (test : Reader.Pass (Reader.controlled E F w))
    {i j : I} {u : J} (hi : w i u ≠ 0) (hj : w j u ≠ 0) (v : J) :
    w i u * w j v = w j u * w i v := by
  let U := h.basis
  let V := k.basis
  rw [← diagonal_table U V] at test
  have ht := corner_pass (U.isometry h) (V.isometry k) test
  let T := Reader.controlled U.shade V.shade w
  obtain ⟨c,hc,hm⟩ := ht (U.read.positive V.read _ hp) (U.read.nonzero V.read _ hi)
  obtain ⟨a,rfl⟩ := U.read.onto i
  obtain ⟨b,rfl⟩ := U.read.onto j
  obtain ⟨x,rfl⟩ := V.read.onto u
  obtain ⟨y,rfl⟩ := V.read.onto v
  let H := expand (U.read.U ⊗ₖ V.read.U) (c • T)
  have hd (s t) : H s t = if s = t then c * w (U.read.label s.1) (V.read.label s.2) else 0 := by
    unfold H T
    rw [expand_scalar,Matrix.smul_apply,smul_eq_mul,U.read.compressed V.read]
    split <;> simp
  have hM : Matched H := Reader.isometric_matched hm _ _ U.read.isometry V.read.isometry
  have dg : Diagonal H := fun s t he => (hd s t).trans (ite_eq_right he)
  have hl := matched_minors hM dg (x := a) (x' := b) (y := x)
    (by simpa only [hd,↓reduceIte] using mul_ne_zero hc hi)
    (by simpa only [hd,↓reduceIte] using mul_ne_zero hc hj) y
  simp only [hd,↓reduceIte] at hl
  rw [mul_mul_mul_comm c _ c,mul_mul_mul_comm c _ c] at hl
  exact mul_left_cancel₀ (mul_ne_zero hc hc) hl

end Conditional

end Holant.Pauli

