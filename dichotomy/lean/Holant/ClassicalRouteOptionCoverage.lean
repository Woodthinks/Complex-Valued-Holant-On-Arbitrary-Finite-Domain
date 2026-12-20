import Holant.ClassicalRouteDescent

/-! Pointwise option comparisons give both directions of menu coverage,
including absent entries in either enumeration. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route

theorem filterMap_cover_right {A B C D : Type} {rel : C → D → Prop}
    (left : List A) (right : List B) (f : A → Option C) (g : B → Option D)
    (cover : ∀ b ∈ right,∃ a ∈ left,Option.Rel rel (f a) (g b)) :
    ∀ v ∈ right.filterMap g,∃ u ∈ left.filterMap f,rel u v := by
  intro v hv
  obtain ⟨b,hb,hg⟩ := List.mem_filterMap.mp hv
  obtain ⟨a,ha,related⟩ := cover b hb
  rw [hg] at related
  cases hf : f a with
  | none => rw [hf] at related; cases related
  | some u =>
    rw [hf] at related
    cases related with
    | some r => exact ⟨u,List.mem_filterMap.mpr ⟨a,ha,hf⟩,r⟩

theorem filterMap_cover_left {A B C D : Type} {rel : C → D → Prop}
    (left : List A) (right : List B) (f : A → Option C) (g : B → Option D)
    (cover : ∀ a ∈ left,∃ b ∈ right,Option.Rel rel (f a) (g b)) :
    ∀ u ∈ left.filterMap f,∃ v ∈ right.filterMap g,rel u v := by
  intro u hu
  obtain ⟨a,ha,hf⟩ := List.mem_filterMap.mp hu
  obtain ⟨b,hb,related⟩ := cover a ha
  rw [hf] at related
  cases hg : g b with
  | none => rw [hg] at related; cases related
  | some v =>
    rw [hg] at related
    cases related with
    | some r => exact ⟨v,List.mem_filterMap.mpr ⟨b,hb,hg⟩,r⟩

/-- Only present numerical entries need a physical representative. -/
theorem filterMap_cover_right_present {A B C D : Type} {rel : C → D → Prop}
    (left : List A) (right : List B) (f : A → Option C) (g : B → Option D)
    (cover : ∀ b ∈ right,∀ v,g b = some v →
      ∃ a ∈ left,Option.Rel rel (f a) (some v)) :
    ∀ v ∈ right.filterMap g,∃ u ∈ left.filterMap f,rel u v := by
  intro v hv
  obtain ⟨b,hb,hg⟩ := List.mem_filterMap.mp hv
  obtain ⟨a,ha,related⟩ := cover b hb v hg
  cases hf : f a with
  | none => rw [hf] at related; cases related
  | some u =>
    rw [hf] at related
    cases related with
    | some r => exact ⟨u,List.mem_filterMap.mpr ⟨a,ha,hf⟩,r⟩

/-- Only present physical entries need a numerical representative. -/
theorem filterMap_cover_left_present {A B C D : Type} {rel : C → D → Prop}
    (left : List A) (right : List B) (f : A → Option C) (g : B → Option D)
    (cover : ∀ a ∈ left,∀ u,f a = some u →
      ∃ b ∈ right,Option.Rel rel (some u) (g b)) :
    ∀ u ∈ left.filterMap f,∃ v ∈ right.filterMap g,rel u v := by
  intro u hu
  obtain ⟨a,ha,hf⟩ := List.mem_filterMap.mp hu
  obtain ⟨b,hb,related⟩ := cover a ha u hf
  cases hg : g b with
  | none => rw [hg] at related; cases related
  | some v =>
    rw [hg] at related
    cases related with
    | some r => exact ⟨v,List.mem_filterMap.mpr ⟨b,hb,hg⟩,r⟩

/-- A decoder for present numerical labels and one comparison per physical
row provide both menu directions, including empty physical row types. -/
theorem present_covers_of_decoder {A B C D : Type} {rel : C → D → Prop}
    (left : List A) (right : List B) (f : A → Option C) (g : B → Option D)
    (encode : A → B) (listed : ∀ a ∈ left,encode a ∈ right)
    (decode : ∀ b ∈ right,∀ v,g b = some v → ∃ a ∈ left,encode a = b)
    (compare : ∀ a ∈ left,Option.Rel rel (f a) (g (encode a))) :
    (∀ b ∈ right,∀ v,g b = some v →
      ∃ a ∈ left,Option.Rel rel (f a) (some v)) ∧
    (∀ a ∈ left,∀ u,f a = some u →
      ∃ b ∈ right,Option.Rel rel (some u) (g b)) := by
  constructor
  · intro b hb v hv
    obtain ⟨a,ha,eq⟩ := decode b hb v hv
    refine ⟨a,ha,?_⟩
    have h := compare a ha
    rw [eq,hv] at h
    exact h
  · intro a ha u hu
    refine ⟨encode a,listed a ha,?_⟩
    have h := compare a ha
    rw [hu] at h
    exact h

end Holant.Pauli.Route
