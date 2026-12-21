import Framework.Support
import Holant.BinaryRowTransfer

/-! A change of coordinates on ordinary matrices. A full-dimensional
space of diagonal matrices supplies each primitive line projector. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
noncomputable section
namespace Holant.Framework.Letters
open Matrix Module Spaces Structure
variable {I D : Type} [Fintype D] [Fintype I] (S : Letters D I)

def coords (M : Matrix D D ℂ) := S.V*M*S.U

variable [DecidableEq I]

def diagMap : (I → ℂ) →ₗ[ℂ] Matrix D D ℂ where
  toFun c := S.U*diagonal c*S.V
  map_add' a b := by rw [← Matrix.add_mul,← Matrix.mul_add,diagonal_add];rfl
  map_smul' _ _ := by rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul];rfl

theorem mapped (c : I → ℂ) : S.coords (S.diagMap c)=diagonal c := by
  change S.V*(S.U*diagonal c*S.V)*S.U=_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,S.vu,Matrix.one_mul,
    Matrix.mul_assoc,S.vu,Matrix.mul_one]

theorem diag_rank : finrank ℂ (LinearMap.range S.diagMap) ≤ Fintype.card I :=
  (LinearMap.finrank_range_le _).trans_eq (finrank_pi _)

variable [DecidableEq D]

theorem range_iff (M : Matrix D D ℂ) :
    M ∈ LinearMap.range S.diagMap ↔ ∀ i j, i ≠ j → S.coords M i j=0 := by
  constructor
  · rintro ⟨c,rfl⟩ i j n
    rw [S.mapped,diagonal_apply_ne _ n]
  · intro h
    have e : diagonal (diag (S.coords M))=S.coords M := by
      ext i j
      by_cases n : i=j
      · subst j; rw [diagonal_apply_eq,diag_apply]
      rw [diagonal_apply_ne _ n,h _ _ n]
    refine ⟨diag (S.coords M),?_⟩
    change S.U*diagonal (diag (S.coords M))*S.V=M
    rw [e,coords,← Matrix.mul_assoc,← Matrix.mul_assoc,S.uv,Matrix.one_mul,
      Matrix.mul_assoc,S.uv,Matrix.mul_one]

omit [DecidableEq D] in
theorem line_matrix (i : I) (a b : D) :
    S.diagMap (Pi.single i 1) a b=S.U a i*S.V i b := by
  change (S.U*diagonal (Pi.single i (1:ℂ))*S.V) a b=_
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal,Pi.single_apply]

def asTensor : Matrix D D ℂ →ₗ[ℂ] Table D Bool where
  toFun M x := M (x false) (x true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asTensor_mem {F : Alphabet D} {M : Matrix D D ℂ}
    (h : M ∈ Submodule.span ℂ (ordinary F)) : asTensor M ∈ on F Bool := by
  induction h using Submodule.span_induction with
  | mem M m =>
    obtain ⟨g,rfl⟩ := m
    have e : asTensor (bend g)=g.eval := by
      funext x
      apply congrArg g.eval
      funext i
      cases i <;> rfl
    rw [e];exact diagram _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ m n => rw [map_add];exact Submodule.add_mem _ m n
  | smul c _ _ m => rw [map_smul];exact Submodule.smul_mem _ c m

theorem projectors {F : Alphabet D}
    (h : LinearMap.range S.diagMap ≤ Submodule.span ℂ (ordinary F)) : S.Projectors F := by
  intro i
  have t := asTensor_mem (h (LinearMap.mem_range_self S.diagMap (Pi.single i 1)))
  have r : asTensor (S.diagMap (Pi.single i 1)) =
      (S.w i)⁻¹ • S.word (fun j : Bool => if j then S.τ i else i) := by
    funext x
    change S.diagMap (Pi.single i 1) _ _ = _
    rw [S.line_matrix]
    simp [V,word,mul_comm,mul_left_comm]
  rw [r] at t
  exact ((on _ _).smul_mem_iff (inv_ne_zero (S.nz _))).mp t

end Holant.Framework.Letters
