import Holant.ListSubset

/-! A deterministic choice from a nonempty set of records. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Book
open scoped Classical
variable {A : Type} (a : Book A) (p : A → Prop)

def First (i : A) := p i ∧ ∀ j, p j → (a.order i).val ≤ (a.order j).val

theorem exists_first (h : ∃ i, p i) : ∃ i, a.First p i := by
  let s := (a.entries.filter (fun i => decide (p i))).toFinset
  have eh (i) : i ∈ s ↔ p i := by simp [s,a.complete]
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,he⟩ := s.exists_min_image (fun i => (a.order i).val) ⟨j,(eh _).mpr hj⟩
  exact ⟨i,(eh _).mp hi,fun k hk => he k ((eh _).mpr hk)⟩

def firstOf (h : ∃ i, p i) := (a.exists_first p h).choose

theorem first_valid (h : ∃ i, p i) : p (a.firstOf p h) := (a.exists_first p h).choose_spec.1

theorem first_iff (h : ∃ i, p i) (i : A) : a.First p i ↔ i = a.firstOf p h := by
  have k : a.First p (a.firstOf p h) := (a.exists_first p h).choose_spec
  constructor
  · intro hi
    exact a.order.injective (Fin.ext (le_antisymm (hi.2 _ k.1) (k.2 _ hi.1)))
  rintro rfl
  exact k

variable {X : Type} {enc : X → Word} {U : X → Type} {d : ∀ x, Book (U x)}
  {f : ∀ x, U x → Prop}

theorem select (h : Listable enc d) (he : ∀ x, ∃ i, f x i)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => d (r y)) i →
      Tests code (fun y => f (r y) (i y))) :
    Read enc d (fun x => (d x).firstOf (f x) (he x)) := by
  apply determine h
  intro Y code r i hr hi
  have t := h.read r hr
  apply ((hf r i hr hi).and (Book.all t (f := fun y j => f (r y) j →
    ((d (r y)).order (i y)).val ≤ ((d (r y)).order j).val) ?_)).iff
  · exact fun y => first_iff _ _ _ _
  intro Z c s j hs hj
  exact (hf (r ∘ s) j (hr.read s hs) hj).imp
    (((listed t hi).read s hs).le (listed (t.read s hs) hj))

end Holant.Oracle.Book
