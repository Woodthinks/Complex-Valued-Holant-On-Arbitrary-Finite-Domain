import Holant.ClassicalBundle

/-!
# Pure tensor marginals

The complement can be indexed in any coordinates. Changing the coordinates on
the retained bundle relabels the rows and columns of its marginal together.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {s t u : Finset I}
  [Fintype X] [Fintype Y] [Fintype Z]
  (f : Config D → ℂ)

def unfoldAt (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) : Matrix X Y ℂ :=
  Matrix.of fun x y => f ((A.split B h).symm (x,y))

def reduced (A : Bundle D s X) : Op X :=
  let M := unfoldAt f A (view D sᶜ) rfl
  M * Mᴴ

theorem reduced_psd (A : Bundle D s X) : (reduced f A).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

omit [Fintype X] in
theorem reduced_eq (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) :
    reduced f A = unfoldAt f A B h * (unfoldAt f A B h)ᴴ := by
  subst t
  let C := view D sᶜ
  have hxy (x : X) (z : Slice D sᶜ) :
      unfoldAt f A C rfl x z = unfoldAt f A B rfl x (C.equiv B z) := by
    apply congrArg f
    apply (A.split B rfl).injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨hx,hz⟩ := A.read_split C rfl x z
    exact Prod.ext hx ((C.equiv_read B _).symm.trans (congrArg (C.equiv B) hz))
  ext x x'
  rw [reduced]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply]
  refine Fintype.sum_equiv (C.equiv B) _ _ fun z => ?_
  rw [hxy x z,hxy x' z]

omit [Fintype X] in
theorem reduced_entry (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) (x x' : X) :
    reduced f A x x' = ∑ y, f ((A.split B h).symm (x,y)) *
      star (f ((A.split B h).symm (x',y))) := by
  rw [reduced_eq f A B h,Matrix.mul_apply]
  rfl

omit [Fintype X] [Fintype Y] in
theorem reduced_submatrix (A : Bundle D s X) (B : Bundle D s Y) :
    reduced f A = (reduced f B).submatrix (A.equiv B) (A.equiv B) := by
  let C := view D sᶜ
  have hxy (x : X) (z : Slice D sᶜ) : (A.split C rfl).symm (x,z) =
      (B.split C rfl).symm (A.equiv B x,z) := by
    apply (B.split C rfl).injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨hx,hz⟩ := A.read_split C rfl x z
    exact Prod.ext ((A.equiv_read B _).symm.trans (congrArg (A.equiv B) hx)) hz
  ext x x'
  rw [Matrix.submatrix_apply,reduced_entry f A C rfl,reduced_entry f B C rfl]
  exact Finset.sum_congr rfl fun z _ => by rw [hxy x z,hxy x' z]

theorem reduced_rank (A : Bundle D s X) (B : Bundle D s Y) :
    (reduced f A).rank = (reduced f B).rank := by
  rw [reduced_submatrix f A B,Matrix.rank_submatrix]

theorem reduced_opposite (A : Bundle D s X) (B : Bundle D t Y) (h : t = sᶜ) :
    (reduced f A).rank = (reduced f B).rank := by
  have h' : s = tᶜ := by simp [h]
  have ht : unfoldAt f A B h = (unfoldAt f B A h')ᵀ := by
    ext x y
    apply congrArg f
    apply (B.split A h').injective
    rw [Equiv.apply_symm_apply]
    obtain ⟨hx,hy⟩ := A.read_split B h x y
    exact Prod.ext hy hx
  rw [reduced_eq f A B h,reduced_eq f B A h',Matrix.rank_self_mul_conjTranspose,
    Matrix.rank_self_mul_conjTranspose,ht,Matrix.rank_transpose]

def NormOne (f : Config D → ℂ) := (∑ a, f a * star (f a)) = 1

theorem reduced_trace (A : Bundle D s X) (hf : NormOne f) : trace (reduced f A) = 1 := by
  let B := view D sᶜ
  have hs := Fintype.sum_equiv (A.split B rfl).symm (fun p => f ((A.split B rfl).symm p) *
      star (f ((A.split B rfl).symm p))) (fun a => f a * star (f a)) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at hs
  simp only [trace,Matrix.diag_apply,reduced_entry f A B rfl]
  exact hs.trans hf

theorem reduced_positive (A : Bundle D s X) (hf : NormOne f) :
    0 < (reduced f A).rank := by
  classical
  have hx : ∃ x, reduced f A x x ≠ 0 := by
    by_contra! he
    have ht := reduced_trace f A hf
    simp [trace,he] at ht
  obtain ⟨x,hx⟩ := hx
  rw [Matrix.rank,Module.finrank_pos_iff_of_free]
  let v : X → ℂ := Pi.single x 1
  refine ⟨⟨⟨_, LinearMap.mem_range_self (reduced f A).mulVecLin v⟩,0,?_⟩⟩
  intro he
  have h := congrFun (congrArg Subtype.val he) x
  change (reduced f A *ᵥ v) x = 0 at h
  exact hx (by simpa only [v,Matrix.mulVec_single_one,Matrix.col_apply] using h)

omit [Fintype X] [Fintype Y] in
theorem reduced_posDef (A : Bundle D s X) (B : Bundle D s Y) (h : (reduced f A).PosDef) :
    (reduced f B).PosDef := by
  rw [reduced_submatrix f B A]
  exact h.submatrix (B.equiv A).injective


end Change

end Holant.Pauli

