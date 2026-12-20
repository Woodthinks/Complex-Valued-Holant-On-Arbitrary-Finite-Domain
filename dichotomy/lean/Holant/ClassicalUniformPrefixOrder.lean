import Holant.ClassicalUniformPrefixCases

/-! A fixed ordering of the other positions contains a first rank change.
The ordering is chosen before the branch; no branch-dependent selection is
used in the physical prefix construction. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

def prefixSet (s : Finset I) (xs : List I) : Finset I := s ∪ xs.toFinset

omit [Fintype I] in
theorem prefixSet_cons (s : Finset I) (x : I) (xs : List I) :
    prefixSet s (x :: xs) = prefixSet (insert x s) xs := by
  ext y
  simp [prefixSet]

namespace Ranks

variable (R : Ranks I) {j : I}

/-- Any list taking an independent prefix to a dependent prefix has a
first change, and the changed position is fresh at that step. -/
theorem first_in_order (nontrivial : 1 < R.dim j) (s : Finset I) (xs : List I)
    (outside : j ∉ s) (different : ∀ i ∈ xs, i ≠ j)
    (old : R.independent j s) (last : R.dependent j (prefixSet s xs)) :
    ∃ before i after, xs = before ++ i :: after ∧
      i ≠ j ∧ i ∉ prefixSet s before ∧ j ∉ prefixSet s before ∧
      R.independent j (prefixSet s before) ∧
      R.dependent j (insert i (prefixSet s before)) := by
  induction xs generalizing s with
  | nil =>
      have contradiction : R.dependent j s := by simpa [prefixSet] using last
      exact False.elim ((R.grows nontrivial old).not_ge (R.drops nontrivial contradiction).le)
  | cons x xs ih =>
      have xne : x ≠ j := different x (by simp)
      have tail : ∀ i ∈ xs, i ≠ j := fun i hi => different i (by simp [hi])
      have outside' : j ∉ insert x s := by simp [xne.symm,outside]
      by_cases change : R.dependent j (insert x s)
      · have fresh : x ∉ s := by
          intro mem
          have same : insert x s = s := Finset.insert_eq_of_mem mem
          have contradiction : R.dependent j s := by simpa [same] using change
          exact (R.grows nontrivial old).not_ge (R.drops nontrivial contradiction).le
        exact ⟨[],x,xs,by simp,xne,by simpa [prefixSet],by simpa [prefixSet],
          by simpa [prefixSet] using old,by simpa [prefixSet] using change⟩
      · have next : R.independent j (insert x s) :=
          (R.either j (insert x s) outside').resolve_right change
        have last' : R.dependent j (prefixSet (insert x s) xs) := by
          simpa [prefixSet_cons] using last
        obtain ⟨before,i,after,split,ine,fresh,outsideBefore,prior,changed⟩ :=
          ih (insert x s) outside' tail next last'
        refine ⟨x :: before,i,after,?_,ine,?_,?_,?_,?_⟩
        · simp [split]
        · simpa [prefixSet_cons] using fresh
        · simpa [prefixSet_cons] using outsideBefore
        · simpa [prefixSet_cons] using prior
        · simpa [prefixSet_cons] using changed

/-- A fixed enumeration of all positions except j always contains its
first change. The result remains valid even when the same order is shared
by every sector of a common physical history. -/
theorem full_first_in_order (j : I) (nontrivial : 1 < R.dim j) (xs : List I)
    (enumerates : xs.toFinset = ({j} : Finset I)ᶜ) :
    ∃ before i after, xs = before ++ i :: after ∧
      i ≠ j ∧ i ∉ prefixSet ∅ before ∧ j ∉ prefixSet ∅ before ∧
      R.independent j (prefixSet ∅ before) ∧
      R.dependent j (insert i (prefixSet ∅ before)) := by
  apply R.first_in_order nontrivial ∅ xs (by simp)
  · intro i hi eq
    have : i ∈ ({j} : Finset I)ᶜ := by rw [← enumerates]; simpa using hi
    simp [eq] at this
  · exact R.independent_empty j
  · simpa [prefixSet,enumerates] using R.full_dependent j

end Ranks

variable {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f)

/-- On an unpaired nontrivial sector, the shared order has a stage
whose center flag is complete. -/
theorem full_order_has_complete (j : I) (nontrivial : 1 < ready.ranks.dim j)
    (unpaired : ∀ i, i ≠ j → ready.ranks.rank {j,i} ≠ 1)
    (xs : List I) (enumerates : xs.toFinset = ({j} : Finset I)ᶜ) :
    ∃ before i after, xs = before ++ i :: after ∧
      prefixComplete ready (j := j) (i := i) (s := prefixSet ∅ before) = true := by
  obtain ⟨before,i,after,split,ine,_,_,prior,changed⟩ :=
    ready.ranks.full_first_in_order j nontrivial xs enumerates
  have pair : ready.ranks.independent j {i} :=
    (ready.ranks.pair nontrivial ine).resolve_right
      (fun h => unpaired i ine (by simpa [Finset.pair_comm] using h.2))
  exact ⟨before,i,after,split,prefixComplete_change ready nontrivial prior changed pair⟩

end Holant.Pauli.Change
