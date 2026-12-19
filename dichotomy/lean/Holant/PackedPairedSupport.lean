import Holant.PackedIncidence
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A closed packed orbit has nondegenerate pairing between the
flattening images at the two ends of each wire. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Packed
open Matrix Finset
open scoped Classical

variable {K C D J : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

omit [Fintype C] [DecidableEq C] in
private theorem unit_column {v : D → K} {d : D} (h : v d ≠ 0) :
    ∃ u : (Matrix D D K)ˣ, ∀ i, u.val i d = v i := by
  let U := (1 : Matrix D D K).updateCol d v
  have hdet : U.det = v d := by
    have e : (fun j => ∑ i, v i • (1 : Matrix D D K) j i) = v := by
      funext j
      simp [Matrix.one_apply, smul_eq_mul]
    have he := Matrix.det_updateCol_sum (1 : Matrix D D K) d v
    rw [e] at he
    simpa [U, smul_eq_mul] using he
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr h)
  obtain ⟨u,hu⟩ := hU
  exact ⟨u,fun i => by rw [hu]; exact Matrix.updateCol_self⟩

private def dualUnit (u : (Matrix D D K)ˣ) : (Matrix D D K)ˣ where
  val := u.invᵀ
  inv := u.valᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.val_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_val, Matrix.transpose_one]

private def atColor (c : C) (b : Bool) (u : (Matrix D D K)ˣ) : Physical.Group K C D :=
  Function.update 1 c (if b then dualUnit (u⁻¹) else u⁻¹)

omit [Fintype C] in
private theorem atColor_ends (c : C) (b : Bool) (u : (Matrix D D K)ˣ) :
    endMatrix (atColor c b u) (c,b) = u.inv ∧
      endMatrix (atColor c b u) (c,!b) = u.valᵀ := by
  cases b <;> constructor <;> ext i j <;>
    simp [endMatrix, atColor, dualUnit, Fiber.entry]

private def dropRow (d : D) (A : Matrix D J K) : Matrix D J K :=
  Matrix.of fun i j => if i = d then 0 else A i j

omit [Fintype C] [DecidableEq C] [Fintype D] in
private theorem dropRow_rank [Fintype J] (d : D) (A : Matrix D J K)
    (hd : Pi.single d 1 ∈ A.mulVecLin.range) : (dropRow d A).rank < A.rank := by
  classical
  simp only [Matrix.rank]
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne
  · rintro y ⟨z,rfl⟩
    have e : (dropRow d A).mulVecLin z =
        A.mulVecLin z - (A.mulVecLin z d) • Pi.single d 1 := by
      funext i
      by_cases hi : i = d
      · subst i
        simp [Matrix.mulVec, dotProduct, dropRow]
      · simp [Matrix.mulVec, dotProduct, dropRow, hi]
    rw [e]
    exact Submodule.sub_mem _ ⟨z,rfl⟩ (Submodule.smul_mem _ _ hd)
  · intro e
    rw [← e] at hd
    obtain ⟨z,hz⟩ := hd
    have hz' := congrFun hz d
    simp [Matrix.mulVec, dotProduct, dropRow] at hz'

private def rowWeight (c : C) (b : Bool) (d : D) (j : C) (i : D) : ℝ :=
  if j = c ∧ i = d then (if b then 1 else -1) else 0

omit [Fintype D] in
private theorem rowWeight_eq (c : C) (b : Bool) (d : D) (x : Word C D) :
    weight (rowWeight c b d) x = (if x (c,!b) = d then (1 : ℝ) else 0) -
      (if x (c,b) = d then 1 else 0) := by
  unfold weight
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [Fintype.sum_bool]
    cases b <;> by_cases h₀ : x (c,false) = d <;> by_cases h₁ : x (c,true) = d <;>
      simp [rowWeight, signed, h₀, h₁]
  · intro j _ hj
    simp [rowWeight, signed, hj]

omit [Field K] [Fintype C] [Fintype D] [DecidableEq D] in
private theorem flatten_row (a : C × Bool) (f : Tensor K C D) (x : Word C D) :
    flatten a f (x a) ((cut a x).2) = f x :=
  congrArg f ((cut a).symm_apply_apply x)

/-- A vector in one flattening image which annihilates the opposite
flattening must vanish. The proof deletes a single row by an admissible
one-parameter degeneration and compares the flattening ranks. -/
theorem Closed.paired_support {f : Tensor K C D} (hf : Closed f) (c : C) (b : Bool)
    {v : D → K} (hv : v ∈ (flatten (c,b) f).mulVecLin.range)
    (hperp : v ᵥ* flatten (c,!b) f = 0) : v = 0 := by
  by_contra hn
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hn
  obtain ⟨u,hu⟩ := unit_column hd
  let g := atColor c b u
  have hg := atColor_ends c b u
  let f' := act g f
  have hrow (j : Rest (c,!b) D) : flatten (c,!b) f' d j = 0 := by
    change flatten (c,!b) (act g f) d j = 0
    rw [flatten_act, hg.2, Matrix.mul_assoc]
    have he : u.valᵀ d = v := funext hu
    change ((u.valᵀ d) ᵥ* (flatten (c,!b) f * (restMatrix (c,!b) g)ᵀ)) j = 0
    rw [he, ← Matrix.vecMul_vecMul, hperp, Matrix.zero_vecMul]
    rfl
  have hcol : Pi.single d 1 ∈ (flatten (c,b) f').mulVecLin.range := by
    obtain ⟨z,hz⟩ := hv
    refine ⟨(restMatrix (c,b) g⁻¹)ᵀ *ᵥ z, ?_⟩
    change flatten (c,b) (act g f) *ᵥ ((restMatrix (c,b) g⁻¹)ᵀ *ᵥ z) = _
    rw [Matrix.mulVec_mulVec, ← flatten_pull, hg.1, ← Matrix.mulVec_mulVec]
    change u.inv *ᵥ ((flatten (c,b) f).mulVecLin z) = _
    rw [hz]
    have hvec : u.val *ᵥ Pi.single d 1 = v := by
      rw [Matrix.mulVec_single_one]
      exact funext hu
    rw [← hvec, Matrix.mulVec_mulVec, Units.inv_val, Matrix.one_mulVec]
  have hz (x : Word C D) (hx : x (c,!b) = d) : f' x = 0 := by
    rw [← flatten_row (c,!b) f' x, hx]
    exact hrow _
  have hs : Safe f' (rowWeight c b d) := by
    intro x h
    rw [rowWeight_eq, ite_eq_right (fun hx => h (hz x hx))]
    split <;> norm_num
  have hgrade : flatten (c,b) (grade f' (rowWeight c b d)) = dropRow d (flatten (c,b) f') := by
    ext i j
    let x := (cut (c,b)).symm (i,j)
    have hi : x (c,b) = i := congrArg Prod.fst ((cut (c,b)).apply_symm_apply (i,j))
    change (if weight (rowWeight c b d) x = 0 then f' x else 0) = (if i = d then 0 else f' x)
    rw [rowWeight_eq, hi]
    by_cases hx : x (c,!b) = d
    · simp [hz x hx]
    · by_cases hd' : i = d <;> simp [hx, hd']
  obtain ⟨g',hg'⟩ := hf g _ hs
  have hr := flatten_rank_act (c,b) g' f
  rw [hg', hgrade] at hr
  exact (dropRow_rank d (flatten (c,b) f') hcol).ne (hr.trans (flatten_rank_act (c,b) g f).symm)

end Holant.Channel.Filtration.Packed
