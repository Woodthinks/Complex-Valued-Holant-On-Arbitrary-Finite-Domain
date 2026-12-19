import Holant.MatchedGap

/-! Multiplying the single-wire spectral bounds over a finite bundle.
The split hypotheses describe the matching of each individual wire with
the remaining wires in each reduced density. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped Classical MatrixOrder ComplexOrder

variable {I D : Type} [DecidableEq I] [Fintype D]

/-- Separate one wire from the remaining coordinates of an assignment. -/
def splitAssignment (i : I) (s : Finset I) (hi : i ∉ s) :
    ((↑(insert i s) : Type) → D) ≃ D × ((↑s : Type) → D) where
  toFun a := (a ⟨i, Finset.mem_insert_self _ _⟩,
    fun j => a ⟨j, Finset.mem_insert_of_mem j.property⟩)
  invFun p j := if h : j.val = i then p.1
    else p.2 ⟨j, (Finset.mem_insert.mp j.property).resolve_left h⟩
  left_inv a := by
    funext j
    dsimp only
    split
    · rename_i h
      exact congrArg a (Subtype.ext h.symm)
    · rfl
  right_inv p := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · exact dite_eq_left rfl
    · have hji : j.val ≠ i := fun e => hi (e ▸ j.property)
      exact dite_eq_right hji

/-- If each one-wire split of each occupied subset is matched, every
bundle has a spectral gap at least the product of its one-wire bounds.
The empty subset is normalized to the identity on its unique assignment. -/
theorem bundle_square_gap
    (ρ : (s : Finset I) → Op ((↑s : Type) → D)) (σ : I → Op D) (w : I → ℂ)
    (h₀ : ρ ∅ = 1) (hw : ∀ i, 0 ≤ w i) (hσ : ∀ i, w i • σ i ≤ σ i * σ i)
    (hs : ∀ (s : Finset I) (i : I) (hi : i ∉ s), ∃ R : Op (D × ((↑s : Type) → D)),
      Matched R ∧ left R = σ i ∧ right R = ρ s ∧
      ρ (insert i s) = R.submatrix (splitAssignment i s hi) (splitAssignment i s hi)) :
    ∀ s : Finset I, (∏ i ∈ s, w i) • ρ s ≤ ρ s * ρ s := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp [h₀]
  | @insert i s hi ih =>
      obtain ⟨R,hR,hl,hr,he⟩ := hs s i hi
      have hd : 0 ≤ ∏ j ∈ s, w j := Finset.prod_nonneg (fun j _ => hw j)
      have h := hR.square_gap hd (hl.symm ▸ hσ i) (hr.symm ▸ ih)
      let e := splitAssignment (D := D) i s hi
      have p : ((R * R).submatrix e e - (w i * ∏ j ∈ s, w j) • R.submatrix e e).PosSemidef :=
        (sub_nonneg.mpr h).posSemidef.submatrix e
      rw [← Matrix.submatrix_mul_equiv R R e e e, ← he] at p
      rw [Finset.prod_insert hi]
      exact sub_nonneg.mp p.nonneg

end Holant.Channel
