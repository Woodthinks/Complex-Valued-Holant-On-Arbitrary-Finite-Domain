import Holant.ClassicalPresentCover

/-!
# Independence of a terminal cut from the encoding of its right bundle
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Terminal

open Change

variable {X Y W Z : Type} [Fintype X] [Fintype Y] [Fintype W] [Fintype Z]
  {R : Op (X × Y)}

theorem embed (h : Terminal R) (U : Matrix W X ℂ) (V : Matrix Z Y ℂ)
    [DecidableEq X] [DecidableEq Y] (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Terminal (expand (U ⊗ₖ V) R) := by
  obtain ⟨M,rfl,hn,i,ht⟩ := h
  let L := (Vᴴ)ᵀ
  have hl : Lᴴ * L = 1 := by
    have he : Lᴴ = Vᵀ := by ext; simp [L]
    rw [he,show L = (Vᴴ)ᵀ from rfl,← Matrix.transpose_mul,hv,Matrix.transpose_one]
  have he : (Lᴴ)ᵀ = V := by ext; simp [L]
  have hs : M.L.IsometricOn U := fun j k => by rw [hu,Matrix.one_mul]
  have hg : M.R.bar.IsometricOn L := fun j k => by rw [hl,Matrix.one_mul]
  refine ⟨M.relocate U L hs hg,?_,hn,i,ht⟩
  rw [Blocks.rho,Blocks.kraus_relocate,Blocks.rho,← he,expand_choi]

theorem relabel (h : Terminal R) (e : Z ≃ Y) :
    Terminal (R.submatrix ((Equiv.refl X).prodCongr e) ((Equiv.refl X).prodCongr e)) := by
  let V := (1 : Op Y).submatrix e id
  have hv : Vᴴ * V = 1 := by
    rw [show V = (1 : Op Y).submatrix e id from rfl,Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one,Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.submatrix_id_id]
  have he := h.embed (1 : Op X) V (by simp) hv
  let g := (Equiv.refl X).prodCongr e
  have ht : ((1 : Op X) ⊗ₖ V) = (1 : Op (X × Y)).submatrix g id := by
    rw [← Matrix.one_kronecker_one]
    rfl
  rw [ht,expand,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,
    ← Matrix.submatrix_id_id R,← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.one_mul,Matrix.mul_one] at he
  exact he

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {i : I} {s : Finset I}
  {f : Config D → ℂ} {A : Bundle D s X}

theorem bundle {hi : i ∉ s} (h : Terminal (reduced f (A.add i hi))) (B : Bundle D s Y) :
    Terminal (reduced f (B.add i hi)) := by
  let e := (Equiv.refl (D i)).prodCongr (B.equiv A)
  have he : reduced f (B.add i hi) = (reduced f (A.add i hi)).submatrix e e := by
    ext x y
    apply reduced_map f (B.add i hi) (A.add i hi) e
    exact fun x => Prod.ext rfl (B.equiv_read A x)
  rw [he]
  exact h.relabel _

end Terminal

end Holant.Pauli

