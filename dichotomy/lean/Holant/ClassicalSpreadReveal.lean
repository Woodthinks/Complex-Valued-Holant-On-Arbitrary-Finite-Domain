import Holant.ClassicalSpreadDrop

/-!
# Physical presentation of a slot marginal

The same two controlled exchanges work for all local tuples at
a vertex. On each tuple their effect is the desired virtual
marginal in the physical coordinates with spectator identities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread

open Change Conditional

variable {X J I : Type} [Fintype X] [DecidableEq X] [Fintype J]
  {E : J → Op X} (L : Grid E) (a : J)
  [Fintype I] [DecidableEq I] {T : I → Type} [∀ i, Nonempty (T i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

def rightView (V : Matrix X (Config T) ℂ) (s : Finset I) :=
  V.submatrix id (splitView T s).symm

omit [DecidableEq X] [∀ i, Fintype (T i)] in
theorem right_iso {V : Matrix X (Config T) ℂ} (h : Vᴴ * V = 1) (s : Finset I) :
    (rightView V s)ᴴ * rightView V s = 1 := by
  rw [rightView,Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ id _
    Function.bijective_id,h,Matrix.submatrix_one_equiv]

omit [DecidableEq X] [Fintype X] [∀ i, DecidableEq (T i)] in
theorem reframe (V : Matrix X (Config T) ℂ) (i : I) (s : Finset I)
    (R : Op ((T i × rest T i) × (Slice T s × Slice T sᶜ))) :
    expand (V ⊗ₖ V) (R.submatrix (observed T i s) (observed T i s)) =
    expand (Slot.chart V i ⊗ₖ rightView V s) R := by
  have he : Slot.chart V i ⊗ₖ rightView V s =
      (V ⊗ₖ V).submatrix (Equiv.refl _) (observed T i s).symm := rfl
  have h := reorder (V ⊗ₖ V) (R.submatrix (observed T i s) (observed T i s))
    (Equiv.refl _) (observed T i s).symm
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] at h
  rw [he]
  exact h

theorem reveal (h : Sectors E) {i : L.I} {s : Finset L.I} (ht : i ∉ s)
    (v : Config (L.T a) → ℂ) :
    state (L.gate {i}) (L.gate s) (E a) (expand (L.V a) (vecMulVec v (star v))) =
      (Fintype.card (L.T a i × Slice (L.T a) s) : ℂ) •
        expand (Slot.chart (L.V a) i ⊗ₖ rightView (L.V a) s)
          (padded (rest (L.T a) i) (Slice (L.T a) sᶜ)
            (reduced v ((Bundle.view (L.T a) s).add i ht))) := by
  rw [Active.lift L h a,transfer ht,expand_scalar,reframe]

end Slot.Spread

end Holant.Pauli

