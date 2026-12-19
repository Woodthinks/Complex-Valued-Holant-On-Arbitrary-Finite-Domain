import Holant.SharedJoint

/-! Simultaneous coordinates for a faithful density and one centralizing direction. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing Interpolation
open scoped MatrixOrder ComplexOrder Classical
variable {ι X : Type} [Fintype X] [DecidableEq X]

theorem pos_coordinates {ρ Y : Op X} (h : ρ.PosDef) (hY : Y.IsHermitian) (hc : Commute Y ρ) :
    ∃ (U : Rot X) (p q : X → ℝ), realRotate U p = ρ ∧ realRotate U q = Y ∧
      ∀ i, 0 < p i := by
  let A : Bool → Op X := fun b => if b then Y else ρ
  obtain ⟨U,r,hr⟩ := joint A
    (by intro i; cases i; exact h.isHermitian; exact hY)
    (by intro i j; cases i <;> cases j
        · exact Commute.refl _
        · exact hc.symm
        · exact hc
        · exact Commute.refl _)
  refine ⟨U,r false,r true,hr false,hr true,fun i => ?_⟩
  have hu : Function.Injective U.val.mulVec := by
    intro x y e
    have he := congrArg U.valᴴ.mulVec e
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,rot_left,Matrix.one_mulVec,
      Matrix.one_mulVec] at he
  have hd := h.conjTranspose_mul_mul_same hu
  have e : U.val * Matrix.diagonal (fun i => (r false i : ℂ)) * U.valᴴ = ρ := hr false
  rw [← e,← Matrix.mul_assoc,← Matrix.mul_assoc,rot_left,Matrix.one_mul,
    Matrix.mul_assoc,rot_left,Matrix.mul_one] at hd
  simpa using Matrix.posDef_diagonal_iff.mp hd i

theorem rotate_add {U : Rot X} {p q : X → ℝ} :
    realRotate U (p + q) = realRotate U p + realRotate U q := by
  simp only [realRotate,rotateDiagonal,Pi.add_apply,Complex.ofReal_add]
  rw [← map_add, Matrix.diagonal_add]

theorem rotate_scale (U : Rot X) (r : ℝ) (p : X → ℝ) :
    realRotate U (r • p) = r • realRotate U p := by
  rw [← Complex.coe_smul,realRotate,realRotate,← rotateDiagonal_smul]
  congr 1
  ext
  simp

theorem commutes_of_refinement {U : Rot X} {p q : X → ℝ} {Z : Op X}
    (h : ∀ i j, p i = p j → q i = q j) (hc : Commute Z (realRotate U p)) :
    Commute Z (realRotate U q) := by
  let g : ℂ → ℂ := fun z => if e : ∃ i, (p i : ℂ) = z then (q e.choose : ℂ) else 0
  have hg : (g ∘ fun i => (p i : ℂ)) = (fun i => (q i : ℂ)) := by
    funext i
    have e : ∃ j, (p j : ℂ) = (p i : ℂ) := ⟨i,rfl⟩
    simp only [Function.comp_apply,g,dite_eq_left e]
    apply Complex.ofReal_inj.mpr
    exact h _ _ (Complex.ofReal_inj.mp e.choose_spec)
  have e := rotated_intertwine U U (fun i => (p i : ℂ)) (fun i => (p i : ℂ)) g hc.eq.symm
  rw [hg] at e
  exact e.symm

end Holant.Channel
