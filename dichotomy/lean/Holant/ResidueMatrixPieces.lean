import Holant.MachineMatrixUnits
import Holant.ResidueIdempotent
import Holant.MachineScanAlgebra

/-! From a split semisimple algebra in its supplied coordinates, obtain
the matrix units and multiplicities of the intrinsic trace projection. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open Matrix

variable {I X K : Type} [Fintype I] [Fintype X] [DecidableEq X] [Field K]
  {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {A : Subalgebra K (Matrix X X K)}

open scoped Classical

private def coordinateUnit (i : I) (a b : B i) : ∀ j, Matrix (B j) (B j) K :=
  Pi.single i (Matrix.single a b 1)

omit [Fintype I] in
private theorem coordinate_mul (i : I) (a b c d : B i) :
    coordinateUnit (K := K) i a b * coordinateUnit i c d =
      if b = c then coordinateUnit i a d else 0 := by
  ext j x y
  by_cases hz : j = i
  · subst j
    by_cases h : b = c
    · subst c
      simp [coordinateUnit, Matrix.single_mul_single_same]
    · simp [coordinateUnit, h]
  · by_cases h : b = c <;> simp [coordinateUnit, Pi.single_eq_of_ne hz, h]

omit [Fintype I] in
private theorem coordinate_cross (i j : I) (h : i ≠ j) (a b : B i) (c d : B j) :
    coordinateUnit (K := K) i a b * coordinateUnit j c d = 0 := by
  ext k x y
  by_cases hk : k = i
  · subst k
    simp [coordinateUnit, Pi.single_eq_of_ne h]
  · simp [coordinateUnit, Pi.single_eq_of_ne hk]

variable (e : (∀ i, Matrix (B i) (B i) K) ≃ₐ[K] A)

private def representedUnit (i : I) (a b : B i) : Matrix X X K :=
  (e (coordinateUnit i a b)).val

omit [Fintype I] in
private theorem represented_mul (i : I) (a b c d : B i) :
    representedUnit e i a b * representedUnit e i c d =
      if b = c then representedUnit e i a d else 0 := by
  have h := congrArg (A.val ∘ e) (coordinate_mul (K := K) i a b c d)
  by_cases he : b = c <;> simpa [representedUnit, he, Function.comp_apply] using h

omit [Fintype I] in
private theorem represented_cross (i j : I) (h : i ≠ j) (a b : B i) (c d : B j) :
    representedUnit e i a b * representedUnit e j c d = 0 := by
  have eq := congrArg (A.val ∘ e) (coordinate_cross (K := K) i j h a b c d)
  simpa [representedUnit, Function.comp_apply] using eq

omit [Fintype I] in
private theorem diag_ne (i : I) (a : B i) : representedUnit e i a a ≠ 0 := by
  intro h
  have hz : coordinateUnit (K := K) i a a = 0 :=
    e.injective (Subtype.ext (h.trans (congrArg Subtype.val (map_zero e)).symm))
  have hf := congrArg (fun U : ∀ j, Matrix (B j) (B j) K => U i a a) hz
  simp [coordinateUnit] at hf

omit [DecidableEq X] in
private theorem rank_pos {P : Matrix X X K} (h : P ≠ 0) : 0 < P.rank := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  let W := P.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  have hd : W.det ≠ 0 := by simpa [W, Matrix.det_fin_one] using hj
  have hr : W.rank = 1 := by rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin]
  have hle : W.rank ≤ P.rank := Matrix.rank_submatrix_le P _ _
  rw [hr] at hle
  exact hle

include e in
/-- A matrix realization of the split algebra gives a complete system
of matrix units for the trace algorithm. -/
theorem pieces_of_split (b : ∀ i, B i)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : K) ≠ 0) :
    ∃ (U : ∀ i, B i → B i → Matrix X X K) (m : I → ℕ), Pieces U m ∧
      Space (Pieces.entries U) = A.toSubmodule := by
  let U := representedUnit e
  let m := fun i => (U i (b i) (b i)).rank
  have hm (i : I) : (m i : K) ≠ 0 :=
    hchar _ (rank_pos (diag_ne e i (b i))) (Matrix.rank_le_card_width _)
  have hdiag (i : I) : (U i (b i) (b i)).trace = (m i : K) := by
    apply idempotent_trace
    exact (represented_mul e i (b i) (b i) (b i) (b i)).trans (ite_eq_left rfl)
  refine ⟨U,m,⟨represented_mul e, represented_cross e, ?_, hm⟩,?_⟩
  · intro i a c
    by_cases h : a = c
    · subst c
      rw [ite_eq_left rfl, ← hdiag]
      have ha : U i a (b i) * U i (b i) a = U i a a :=
        (represented_mul e i a (b i) (b i) a).trans (ite_eq_left rfl)
      have hb : U i (b i) a * U i a (b i) = U i (b i) (b i) :=
        (represented_mul e i (b i) a a (b i)).trans (ite_eq_left rfl)
      rw [← ha, ← hb, Matrix.trace_mul_comm]
    · rw [ite_eq_right h]
      apply (Matrix.isNilpotent_trace_of_isNilpotent _).eq_zero
      refine ⟨2,?_⟩
      rw [pow_two]
      exact (represented_mul e i a c a c).trans (ite_eq_right (Ne.symm h))
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,a,c⟩,rfl⟩
      exact (e (coordinateUnit i a c)).property
    · intro V hV
      let z := e.symm ⟨V,hV⟩
      have hz : (∑ i, ∑ a, ∑ c, z i a c • coordinateUnit i a c) = z := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, coordinateUnit]
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
        · simp only [Pi.single_eq_same, Matrix.smul_single, smul_eq_mul, mul_one]
          exact (Matrix.matrix_eq_sum_single (z j)).symm
        · intro i _ hi
          simp [Pi.single_eq_of_ne (Ne.symm hi)]
      let f := (A.val.comp e.toAlgHom).toLinearMap
      have he := congrArg f hz
      simp only [map_sum, map_smul] at he
      change (∑ i, ∑ a, ∑ c, z i a c • U i a c) = f z at he
      have hv : f z = V := congrArg Subtype.val (e.apply_symm_apply ⟨V,hV⟩)
      rw [← hv, ← he]
      exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun a _ =>
        Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨⟨i,a,c⟩,rfl⟩)

namespace Transfer
variable {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y] [IsAlgClosed K]
  {F : Matrix (X × Y) Z K} {G : Matrix Z (X × Y) K} {T : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K}

theorem Record.trace_pieces (h : Record F G T 1 Q)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ Fintype.card X → (n : K) ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ)
      (U : ∀ i, Fin (d i) → Fin (d i) → Matrix X X K) (m : Fin n → ℕ),
      Pieces U m ∧ Space (Pieces.entries U) = (transportAlgebra F).toSubmodule ∧
      Pieces.normalized U m = Q := by
  obtain ⟨n,d,hd,⟨q⟩⟩ := h.transport_blocks
  let b (i : Fin n) : Fin (d i) := ⟨0,Nat.pos_of_ne_zero (hd i).out⟩
  obtain ⟨U,m,hU,hs⟩ := pieces_of_split q.symm b hchar
  refine ⟨n,d,U,m,hU,hs,?_⟩
  have p := hU.projected
  rw [hs] at p
  exact Projection.unique p h.projected

end Transfer
end Holant.Oracle.Chart
