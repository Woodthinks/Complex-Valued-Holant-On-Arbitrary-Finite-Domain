import Framework.Bending

/-! The cone of a matrix monoid determines its row, including the singular outside test and finiteness of its actual invertible directions. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Rows
open Interpolation Structure Matrix

variable {D : Type} [Fintype D] [DecidableEq D]
variable {S T : Submonoid (Matrix D D ℂ)}

def whole (S : Submonoid (Matrix D D ℂ)) := cone (tab '' (S : Set (Matrix D D ℂ)))

theorem unit_part {M : Matrix D D ℂ} (a : IsUnit M) :
    M ∈ boundary S ↔ tab M ∈ whole S := by
  constructor
  · intro h
    apply cone_mono _ h
    rintro _ ⟨X,k,rfl⟩
    exact subset_cone _ ⟨X,k.1,rfl⟩
  exact fun h => invertible_part _ h a

theorem dominates (h : whole S ⊆ whole T) : boundary S ⊆ boundary T := by
  intro M k
  apply cone_mono _ k
  rintro _ ⟨X,m,rfl⟩
  exact (unit_part m.2).mpr (h (subset_cone _ ⟨X,m.1,rfl⟩))

theorem all_iff :
    (∀ M ∈ S, M ∈ boundary S) ↔ ∀ M : Matrix D D ℂ, tab M ∈ whole S → M ∈ boundary S := by
  constructor
  · intro h M k
    apply cone_mono _ k
    rintro _ ⟨X,m,rfl⟩
    exact h X m
  exact fun h M m => h M (subset_cone _ ⟨M,m,rfl⟩)

variable [Nonempty D]

theorem direction_le (h : whole S ⊆ whole T) (a : (directions T).Finite) :
    directions S ⊆ directions T := by
  rintro _ ⟨X,m,rfl⟩
  have k := (finite_boundary a m.2.ne_zero).mp (dominates h (include_unit m))
  obtain ⟨_,⟨Y,t,rfl⟩,c,u,e⟩ := k
  exact ⟨Y,t,scalarOrbit_eq_iff.mpr ⟨c,u,e⟩⟩

theorem same_row (h : whole S=whole T) : row S=row T := by
  classical
  have b : boundary S=boundary T := Set.Subset.antisymm (dominates h.subset)
    (dominates h.symm.subset)
  have k : (directions S).Finite ↔ (directions T).Finite :=
    ⟨fun s => s.subset (direction_le h.symm.subset s),fun t => t.subset (direction_le h.subset t)⟩
  unfold row
  simp only [k,all_iff,h]
  simp only [b]

end Holant.Framework.Rows
