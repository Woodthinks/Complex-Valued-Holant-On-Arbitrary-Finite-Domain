import Holant.SixFloor

/-! A finite colouring of rectangular isometries controls all same-colour
overlaps in a prescribed neighbourhood of the identity. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}



open Topology
variable [Fintype X] [Fintype Y] [DecidableEq Y]

abbrev Columns (X Y : Type) [Fintype X] [DecidableEq Y] :=
  {M : Matrix X Y ℂ // Mᴴ * M = 1}

omit [Fintype Y] in
theorem column_bound (M : Columns X Y) (i : X) (j : Y) : ‖M.val i j‖ ≤ 1 := by
  have h := congrArg (fun A : Op Y => A j j) M.property
  have he : ∑ k, Complex.normSq (M.val k j) = 1 := by
    have hr := congrArg Complex.re h
    simpa [Matrix.mul_apply,Complex.star_def,Complex.normSq_apply,Complex.re_sum] using hr
  have hk := Finset.single_le_sum (f := fun k => Complex.normSq (M.val k j))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  rw [he,Complex.normSq_eq_norm_sq] at hk
  nlinarith [norm_nonneg (M.val i j)]

omit [Fintype Y] in
theorem compact_columns : CompactSpace (Columns X Y) := by
  let B := {A : Matrix X Y ℂ | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hb : IsCompact B := (isCompact_closedBall (0 : ℂ) 1).matrix
  have hc : IsClosed {A : Matrix X Y ℂ | Aᴴ * A = 1} :=
    isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
  apply isCompact_iff_compactSpace.mp (hb.of_isClosed_subset hc _)
  intro A h i j
  rw [Metric.mem_closedBall,dist_zero_right]
  exact column_bound ⟨A,h⟩ i j

omit [Fintype Y] in
theorem colours (X : Type) [Fintype X] {s : Set (Op Y)} (hs : s ∈ 𝓝 1) :
    ∃ (n : ℕ) (f : Columns X Y → Fin n), ∀ U V, f U = f V → U.valᴴ * V.val ∈ s := by
  let : CompactSpace (Columns X Y) := compact_columns
  have a (U : Columns X Y) : ∃ W : Set (Columns X Y), IsOpen W ∧ U ∈ W ∧
      ∀ A ∈ W, ∀ B ∈ W, A.valᴴ * B.val ∈ s := by
    have ht : Continuous (fun p : Columns X Y × Columns X Y => p.1.valᴴ * p.2.val) :=
      (continuous_subtype_val.comp continuous_fst).matrix_conjTranspose.matrix_mul
        (continuous_subtype_val.comp continuous_snd)
    have hh := ht.tendsto (U,U)
    simp only [U.property] at hh
    obtain ⟨u,t,hu,hU,ht,hV,hut⟩ := mem_nhds_prod_iff'.mp (hh hs)
    exact ⟨u ∩ t,hu.inter ht,⟨hU,hV⟩,fun A hA B hB => hut (a := (A,B)) ⟨hA.1,hB.2⟩⟩
  choose W hw hU g using a
  obtain ⟨t,h⟩ := isCompact_univ.elim_finite_subcover W hw
    (fun U _ => Set.mem_iUnion.mpr ⟨U,hU U⟩)
  have b (U : Columns X Y) : ∃ i : ↥t, U ∈ W i.val := by
    obtain ⟨V,hV,e⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ U))
    exact ⟨⟨V,hV⟩,e⟩
  choose f hf using b
  refine ⟨_,fun U => Fintype.equivFin ↥t (f U),fun U V heq => ?_⟩
  exact g _ U (hf U) V (((Fintype.equivFin ↥t).injective heq).symm ▸ hf V)

end Holant.Six
