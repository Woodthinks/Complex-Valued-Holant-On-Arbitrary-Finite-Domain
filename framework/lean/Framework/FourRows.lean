import Framework.Generators

/-! The pin forces an external point. In the infinite row a single off-diagonal coordinate separates it from the unit cone. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

variable {c : Kind} {r : Row} {M : Mat}

theorem inside (c : Kind) (p : pinned r=false) :
    ordinary (lang r c) ⊆ ordinaryCone (lang r c) := by
  rw [← Rows.one_wire_boundary]
  intro A h
  by_cases z : A=0
  · rw [z];exact Rows.zero_mem _
  exact Rows.include_unit ⟨h,(rule h z).unit p⟩

theorem cone_entry (h : M ∈ ordinaryCone (lang r c)) {i j : D} (t : i ≠ j) : M i j=0 := by
  have v := h (MvPolynomial.X (i,j)) (by
    rintro _ ⟨B, ⟨_, ⟨A,l,rfl⟩,z,_,rfl⟩,rfl⟩
    rw [MvPolynomial.eval_X,Interpolation.tab,Matrix.smul_apply,diagonals l,diagonal_apply_ne _ t,smul_zero])
  rw [MvPolynomial.eval_X] at v
  exact v

theorem outside_I (c : Kind) : ∃ N ∈ ordinary (lang .I1 c), N ∉ ordinaryCone (lang .I1 c) := by
  refine ⟨_,pin_mem .I1 c,fun h => ?_⟩
  have u := cone_entry h (i := (0,0)) (j := (1,0)) (by decide)
  simp [pin,lift,growth,pinned] at u

theorem outside_F (c : Kind) : ∃ N ∈ ordinary (lang .F1 c), N ∉ ordinaryCone (lang .F1 c) := by
  have m := pin_mem .F1 c
  refine ⟨_,m,(outside_ordinaryCone_iff_of_finite (finite_classes _ rfl) m).mpr ⟨?_,?_⟩⟩
  · intro e
    have k := Matrix.ext_iff.mpr e (0,0) (0,0)
    simp [pin,lift,growth,pinned] at k
  · apply det_eq_zero_of_row_eq_zero (1,0)
    intro i
    simp [pin,lift,pinned]

theorem rows (r : Row) (c : Kind) : InRow (lang r c) r := by
  cases r
  · exact ⟨finite_classes _ rfl,inside _ rfl⟩
  · exact ⟨finite_classes _ rfl,outside_F c⟩
  · exact ⟨infinite_classes _ rfl,inside _ rfl⟩
  · exact ⟨infinite_classes _ rfl,outside_I c⟩

end Holant.Framework.Examples
