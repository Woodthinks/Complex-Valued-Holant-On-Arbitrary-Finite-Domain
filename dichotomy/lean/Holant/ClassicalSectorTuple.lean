import Holant.ClassicalCombinedCatalog
import Holant.MachineRegisteredNaming

/-! A sector tag selects one component of a tuple of physical line
registers. The remaining components are fixed, so each physical line
has one tuple representative and no multiplicity is introduced. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open ClassicalSum
open scoped Classical

variable {K : Type} [DecidableEq K]
  {L : K → Type} (default : ∀ k,L k)

def encode (p : Σ k,L k) : K × (∀ k,L k) :=
  (p.1,Function.update default p.1 p.2)

theorem encode_selected (k : K) (a : L k) : (encode default ⟨k,a⟩).2 k = a := by
  simp [encode]

theorem encode_other (k j : K) (a : L k) (ne : j ≠ k) :
    (encode default ⟨k,a⟩).2 j = default j := by
  simp [encode,Function.update_of_ne ne]

theorem encode_injective : Function.Injective (encode default) := by
  intro ⟨k,a⟩ ⟨j,b⟩ eq
  have tags : k = j := congrArg Prod.fst eq
  subst j
  have values := congrFun (congrArg Prod.snd eq) k
  have ab : a = b := by simpa [encode] using values
  cases ab
  rfl

def embedding : (Σ k,L k) ↪ K × (∀ k,L k) :=
  ⟨encode default,encode_injective default⟩

def valid (k : K) (row : ∀ j,L j) : Prop :=
  ∀ j,j ≠ k → row j = default j

theorem valid_update (k : K) (a : L k) : valid default k (Function.update default k a) := by
  intro j ne
  exact Function.update_of_ne ne _ _

theorem valid_eq_update (k : K) (row : ∀ j,L j) (h : valid default k row) :
    Function.update default k (row k) = row := by
  funext j
  by_cases eq : j = k
  · subst j
    simp
  · simpa [Function.update_of_ne eq] using (h j eq).symm

/-- The packet letter at the selected tag determines the whole tuple. -/
def embeddingAt (k : K) : L k ↪ (∀ j,L j) where
  toFun a := Function.update default k a
  inj' := by
    intro a b eq
    have h := congrFun eq k
    simpa using h

theorem embeddingAt_selected (k : K) (a : L k) : embeddingAt default k a k = a := by
  exact Function.update_self k a default

theorem embeddingAt_other (k j : K) (a : L k) (ne : j ≠ k) :
    embeddingAt default k a j = default j := by
  exact Function.update_of_ne ne a default

theorem embeddingAt_range (k : K) (row : ∀ j,L j) :
    row ∈ Set.range (embeddingAt default k) ↔ valid default k row := by
  constructor
  · rintro ⟨a,rfl⟩
    exact valid_update default k a
  · intro h
    exact ⟨row k,valid_eq_update default k row h⟩

theorem encoded_iff (k : K) (row : ∀ j,L j) :
    (k,row) ∈ Set.range (encode default) ↔ valid default k row := by
  constructor
  · rintro ⟨⟨j,a⟩,eq⟩
    have tag : j = k := congrArg Prod.fst eq
    subst j
    have values : Function.update default k a = row := congrArg Prod.snd eq
    rw [← values]
    exact valid_update default k a
  · intro good
    exact ⟨⟨k,row k⟩,Prod.ext rfl (valid_eq_update default k row good)⟩

variable {R : Type} [AddCommMonoid R]

def value (k : K) (weight : L k → R) (row : ∀ j,L j) : R :=
  if valid default k row then weight (row k) else 0

theorem value_encode (k : K) (weight : L k → R) (a : L k) :
    value default k weight (encode default ⟨k,a⟩).2 = weight a := by
  simp [value,encode,valid_update]

omit [DecidableEq K] in
theorem value_invalid (k : K) (weight : L k → R) (row : ∀ j,L j)
    (bad : ¬valid default k row) : value default k weight row = 0 := by
  simp [value,bad]

omit [DecidableEq K] in
theorem value_ne_zero (k : K) (weight : L k → R) (row : ∀ j,L j) :
    value default k weight row ≠ 0 ↔ valid default k row ∧ weight (row k) ≠ 0 := by
  by_cases good : valid default k row <;> simp [value,good]

variable [Fintype K] [∀ k,Fintype (L k)]

/-- Summing the constrained tuple gives exactly one copy of each line. -/
theorem sum_value (k : K) (weight : L k → R) :
    (∑ row,value default k weight row) = ∑ a,weight a := by
  calc
    _ = ∑ row ∈ Finset.univ.filter (valid default k),weight (row k) := by
      rw [Finset.sum_filter]
      rfl
    _ = ∑ a,weight a := by
      apply Finset.sum_bij (fun row _ => row k)
      · intro row member
        exact Finset.mem_univ _
      · intro row hr row' hr' same
        have h := (Finset.mem_filter.mp hr).2
        have h' := (Finset.mem_filter.mp hr').2
        calc
          row = Function.update default k (row k) := (valid_eq_update default k row h).symm
          _ = Function.update default k (row' k) := by rw [same]
          _ = row' := valid_eq_update default k row' h'
      · intro a _
        refine ⟨Function.update default k a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          valid_update default k a⟩,?_⟩
        simp
      · intro row member
        rfl

end Holant.Pauli.Display.SectorTuple
