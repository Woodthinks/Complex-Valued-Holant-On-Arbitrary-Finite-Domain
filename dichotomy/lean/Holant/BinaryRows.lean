import Holant.BinaryRowFinite

/-! The four structural rows use the number of invertible projective
classes and membership of actual transfers in the affine cone. They are
independent of the four structural columns. -/

set_option autoImplicit false

namespace Holant.Structure

inductive Row where
  | F0 | F1 | I0 | I1
  deriving DecidableEq

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def InRow : Row → Prop
  | .F0 => (ordinaryClasses F).Finite ∧ ordinary F ⊆ ordinaryCone F
  | .F1 => (ordinaryClasses F).Finite ∧ ∃ M ∈ ordinary F, M ∉ ordinaryCone F
  | .I0 => (ordinaryClasses F).Infinite ∧ ordinary F ⊆ ordinaryCone F
  | .I1 => (ordinaryClasses F).Infinite ∧ ∃ M ∈ ordinary F, M ∉ ordinaryCone F

theorem row_partition : ∃! r, InRow F r := by
  classical
  by_cases fin : (ordinaryClasses F).Finite
  · by_cases sub : ordinary F ⊆ ordinaryCone F
    · refine ⟨.F0, ⟨fin, sub⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · rfl
      · exact (Set.not_subset.mpr h.2 sub).elim
      · exact (h.1 fin).elim
      · exact (h.1 fin).elim
    · refine ⟨.F1, ⟨fin, Set.not_subset.mp sub⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact (sub h.2).elim
      · rfl
      · exact (h.1 fin).elim
      · exact (h.1 fin).elim
  · by_cases sub : ordinary F ⊆ ordinaryCone F
    · refine ⟨.I0, ⟨fin, sub⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact (fin h.1).elim
      · exact (fin h.1).elim
      · rfl
      · exact (Set.not_subset.mpr h.2 sub).elim
    · refine ⟨.I1, ⟨fin, Set.not_subset.mp sub⟩, ?_⟩
      rintro (_ | _ | _ | _) h
      · exact (fin h.1).elim
      · exact (fin h.1).elim
      · exact (sub h.2).elim
      · rfl

theorem inRow_F1_iff :
    InRow F .F1 ↔ (ordinaryClasses F).Finite ∧
      ∃ G : Diagram F Bool, bend G ≠ 0 ∧ (bend G).det = 0 := by
  constructor
  · rintro ⟨fin, M, hM, ho⟩
    obtain ⟨G, rfl⟩ := hM
    exact ⟨fin, G, outside_ordinaryCone ⟨G, rfl⟩ ho⟩
  · rintro ⟨fin, G, hn, hd⟩
    have hg : bend G ∈ ordinary F := ⟨G, rfl⟩
    exact ⟨fin, _, hg, (outside_ordinaryCone_iff_of_finite fin hg).mpr ⟨hn, hd⟩⟩

/-- Each outside case has an actual diagram witnessing it. -/
theorem outside_rows_iff :
    InRow F .F1 ∨ InRow F .I1 ↔ ∃ G : Diagram F Bool,
      bend G ∉ ordinaryCone F ∧ bend G ≠ 0 ∧ (bend G).det = 0 := by
  constructor
  · intro h
    obtain ⟨M, hM, ho⟩ := h.elim (fun hf => hf.2) (fun hi => hi.2)
    obtain ⟨G, rfl⟩ := hM
    exact ⟨G, ho, outside_ordinaryCone ⟨G, rfl⟩ ho⟩
  · rintro ⟨G, ho, _⟩
    have out : ∃ M ∈ ordinary F, M ∉ ordinaryCone F := ⟨bend G, ⟨G, rfl⟩, ho⟩
    by_cases fin : (ordinaryClasses F).Finite
    · exact Or.inl ⟨fin, out⟩
    · exact Or.inr ⟨fin, out⟩

def InCell (rc : Row × Column) : Prop := InRow F rc.1 ∧ InColumn F rc.2

theorem cell_partition : ∃! rc, InCell F rc := by
  obtain ⟨r, hr, ur⟩ := row_partition F
  obtain ⟨c, hc, uc⟩ := column_partition F
  exact ⟨(r, c), ⟨hr, hc⟩, fun rc h => Prod.ext (ur rc.1 h.1) (uc rc.2 h.2)⟩

end Holant.Structure
