import Framework.Interpolation
import Framework.Rows
import Holant.FiniteProducts

/-! A fixed menu of ordinary units suffices for all tensor degrees. The proof uses the companion's finite product theorem over a common number field. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Query
open Matrix Interpolation

variable {A D : Type} [Fintype D] [DecidableEq D]

abbrev Mat (D : Type) := Matrix D D ℂ

def word (f : A → Mat D) (w : List A) := (w.map f).prod

theorem row (f : A → Mat D) (w : List A) :
    run (fun i => liftLeft D (f i)) (tab 1) w=tab (word f w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change liftLeft D (f a) *ᵥ run (fun i => liftLeft D (f i)) (tab 1) w=_
    rw [ih]
    exact left_action (f a) (word f w)

theorem legal {S : Submonoid (Mat D)} {f : A → Mat D} (h : ∀ i, f i ∈ S)
    (w : List A) : word f w ∈ S := by
  induction w with
  | nil => exact S.one_mem
  | cons i w ih => exact S.mul_mem (h i) ih

theorem expansion {l : List (Mat D)} (f : A → Mat D) (h : ∀ X ∈ l, X ∈ Set.range f) :
    products l ⊆ Set.range (word f) := by
  induction l with
  | nil =>
    rintro _ rfl
    exact ⟨[],rfl⟩
  | cons a l ih =>
    rintro _ ⟨k,b,m,rfl⟩
    obtain ⟨i,rfl⟩ := h a List.mem_cons_self
    obtain ⟨w,rfl⟩ := ih (fun _ e => h _ (List.mem_cons_of_mem (f i) e)) m
    refine ⟨List.replicate k i ++ w,?_⟩
    simp [word]

theorem finite_menu (K : Type) [Field K] [Algebra K ℂ] [CharZero K] [FiniteDimensional ℚ K]
    (S : Submonoid (Mat D)) (h : ∀ X ∈ S, Torsion.Defined K X) :
    ∃ (A : Type) (_ : Fintype A) (f : A → Mat D), (∀ i, f i ∈ Rows.units S) ∧
      Rows.boundary S={M | tab M ∈ cone (Set.range (fun w => tab (word f w)))} := by
  classical
  obtain ⟨l,g,u⟩ := matrix_blocks K (S := (Rows.units S : Set (Mat D)))
    (fun X m => h X m.1) (fun _ m => m.2)
  let A := {X // X ∈ l}
  let f : A → Mat D := Subtype.val
  have good : ∀ i, f i ∈ Rows.units S := fun i =>
    (Submonoid.closure_le.mpr (Set.Subset.refl (Rows.units S : Set (Mat D)))) (g _ i.property)
  refine ⟨A,inferInstance,f,good,?_⟩
  apply Set.ext
  intro X
  constructor
  · intro k
    apply cone_mono _ (u k)
    rintro _ ⟨M,m,rfl⟩
    obtain ⟨w,rfl⟩ := expansion f (l := l) (fun M t => ⟨⟨M,t⟩,rfl⟩) m
    exact subset_cone _ (Set.mem_range_self w)
  intro t
  apply cone_mono _ t
  rintro _ ⟨w,rfl⟩
  exact subset_cone _ ⟨_,legal good w,rfl⟩

end Holant.Framework.Query
