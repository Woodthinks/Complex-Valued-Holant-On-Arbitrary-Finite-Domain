import Holant.ScalarBookPairLift
import Holant.MachineRouteProjectiveInvertible

/-! A bounded nonsingular book slice can be normalized in the common
place. Every nonzero normalized entry survives reduction. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Pauli Pauli.Sites.Selection.Plan.Viewed Slot.Toral PhaseFlow.Palette Oracle.Tour
open scoped Classical ComplexOrder

variable {X Y k : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Field k] (π : Descent.Place k) {L : Set ℂ} {d : ℕ}
  (M : Matrix X Y ℂ) (dim : Fintype.card X = Fintype.card Y)

omit [Nonempty X] in
theorem proportional_enumeratedDet_ne_zero (proportional : Proportional M) :
    enumeratedDet M dim ≠ 0 := by
  let e := (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm
  let f := (Fintype.equivFinOfCardEq dim.symm).symm
  let A := M.submatrix e f
  obtain ⟨u,positive,left,_⟩ := proportional
  have product : A * Aᴴ = u • 1 := by
    change M.submatrix e f * (M.submatrix e f)ᴴ = _
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,left]
    exact congrArg (fun Q : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X)) ℂ => u • Q)
      (Matrix.submatrix_one_equiv e)
  have det := congrArg Matrix.det product
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at det
  exact left_ne_zero_of_mul (det.trans_ne (pow_ne_zero _ positive.ne'))

omit [DecidableEq X] [DecidableEq Y] in
theorem normalized_menu_pair (bound : Fintype.card X ≤ d)
    (listed : ∀ i j,M i j ∈ L) (invertible : enumeratedDet M dim ≠ 0) :
    ∃ (c : ℂ) (U : Matrix X Y ℂ),c ≠ 0 ∧ U = c • M ∧
      enumeratedDet U dim = 1 ∧ ∀ i j,U i j ∈ detNormalized L d := by
  let e := (Fintype.equivFinOfCardEq (rfl : Fintype.card X = Fintype.card X)).symm
  let f := (Fintype.equivFinOfCardEq dim.symm).symm
  let A := M.submatrix e f
  have entries (i j) : A i j ∈ L := listed (e i) (f j)
  have determinant : A.det ≠ 0 := invertible
  obtain ⟨c,hc,hd,menu⟩ := normalize_matrix Fintype.card_pos bound entries determinant
  refine ⟨c,c • M,hc,rfl,hd,?_⟩
  intro i j
  have h := menu (e.symm i) (f.symm j)
  change c * M (e (e.symm i)) (f (f.symm j)) ∈ _ at h
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  exact h

theorem normalized_menu_pair_lifts (bound : Fintype.card X ≤ d)
    (listed : ∀ i j,M i j ∈ L) (invertible : enumeratedDet M dim ≠ 0)
    (proportional : Proportional M) (avoid : π.Avoids (protect (detNormalized L d))) :
    ∃ (c : ℂ) (U : Matrix X Y ℂ) (P : Matrix X Y k) (Q : Matrix Y X k),
      c ≠ 0 ∧ U = c • M ∧ enumeratedDet U dim = 1 ∧
      Along π U P ∧ Along π Uᴴ Q ∧ P * Q = 1 ∧ Q * P = 1 ∧
      ∀ i j,U i j ≠ 0 → P i j ≠ 0 := by
  obtain ⟨c,U,hc,shape,det,menu⟩ := normalized_menu_pair M dim bound listed invertible
  have prop : Proportional U := shape.symm ▸ proportional.scale hc
  have unitary := det_one_pair_unitary prop dim det
  obtain ⟨P,Q,along,adjoint,left,right⟩ := unitary_pair_lifts π unitary menu avoid
  refine ⟨c,U,P,Q,hc,shape,det,along,adjoint,left,right,?_⟩
  obtain ⟨P₀,source,residue⟩ := along
  intro i j live
  have entry : π.A.subtype (P₀ i j) = U i j := congrFun (congrFun source i) j
  have good : π.A.valuation (π.A.subtype (P₀ i j)) = 1 := by
    rw [entry]
    exact avoid _ (Or.inl (menu i j)) live
  have survives := (π.unit_iff (P₀ i j)).mpr good
  have eq : π.reduce (P₀ i j) = P i j := congrFun (congrFun residue i) j
  exact eq ▸ survives

theorem normalized_proportional_pair_lifts (bound : Fintype.card X ≤ d)
    (listed : ∀ i j,M i j ∈ L) (proportional : Proportional M)
    (avoid : π.Avoids (protect (detNormalized L d))) :
    ∃ (c : ℂ) (U : Matrix X Y ℂ) (P : Matrix X Y k) (Q : Matrix Y X k),
      c ≠ 0 ∧ U = c • M ∧ enumeratedDet U dim = 1 ∧
      Along π U P ∧ Along π Uᴴ Q ∧ P * Q = 1 ∧ Q * P = 1 ∧
      ∀ i j,U i j ≠ 0 → P i j ≠ 0 :=
  normalized_menu_pair_lifts π M dim bound listed
    (proportional_enumeratedDet_ne_zero M dim proportional) proportional avoid

include dim in
theorem proportional_integral_slice_invertible (A : Matrix X Y π.A)
    (bound : Fintype.card X ≤ d)
    (listed : ∀ i j,π.A.subtype (A i j) ∈ L)
    (proportional : Proportional (A.map π.A.subtype))
    (avoid : π.Avoids (protect (detNormalized L d))) (live : A.map π.reduce ≠ 0) :
    ∃ R : Matrix Y X k,A.map π.reduce * R = 1 ∧ R * A.map π.reduce = 1 := by
  obtain ⟨c,U,P,Q,hc,shape,_,along,_,left,right,entries⟩ :=
    normalized_proportional_pair_lifts π (A.map π.A.subtype) dim bound listed proportional avoid
  have paired : P * Q = 1 ∧ Q * P = 1 := ⟨left,right⟩
  exact live_projective_pair_invertible π A U P Q along paired entries ⟨c,hc,shape⟩ live

end Holant.Oracle.Chart.Transfer
