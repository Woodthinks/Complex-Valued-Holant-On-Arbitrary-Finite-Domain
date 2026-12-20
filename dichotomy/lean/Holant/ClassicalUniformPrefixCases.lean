import Holant.ClassicalWindow

/-! The fixed prefix test has three branchwise rank cases. On the
first change, an unpaired position has the two independent marginals
and equal dimensions used in the Pauli-center argument. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f) {j i : I} {s : Finset I}

inductive PrefixCase : Prop
  | already : ready.ranks.dependent j s → PrefixCase
  | remains : ready.ranks.independent j s → ready.ranks.independent j (insert i s) → PrefixCase
  | change : ready.ranks.independent j s → ready.ranks.dependent j (insert i s) →
      ready.ranks.dim i = ready.ranks.dim j → ready.ranks.independent i s →
      ready.ranks.independent j {i} → PrefixCase

def prefixComplete : Bool :=
  decide (1 < ready.ranks.dim j ∧ ready.ranks.independent j s ∧
    ready.ranks.dependent j (insert i s) ∧ ready.ranks.independent j {i})

theorem independent_not_dependent {t : Finset I} (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j t) (dependent : ready.ranks.dependent j t) : False :=
  (ready.ranks.grows nontrivial independent).not_ge (ready.ranks.drops nontrivial dependent).le

theorem prefixComplete_already (nontrivial : 1 < ready.ranks.dim j)
    (dependent : ready.ranks.dependent j s) : prefixComplete ready (j := j) (i := i) (s := s) = false := by
  simp only [prefixComplete,decide_eq_false_iff_not]
  rintro ⟨_,independent,_,_⟩
  exact independent_not_dependent ready nontrivial independent dependent

theorem prefixComplete_remains (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j (insert i s)) :
    prefixComplete ready (j := j) (i := i) (s := s) = false := by
  simp only [prefixComplete,decide_eq_false_iff_not]
  rintro ⟨_,_,dependent,_⟩
  exact independent_not_dependent ready nontrivial independent dependent

theorem prefixComplete_change (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j s)
    (dependent : ready.ranks.dependent j (insert i s))
    (pair : ready.ranks.independent j {i}) :
    prefixComplete ready (j := j) (i := i) (s := s) = true := by
  simp [prefixComplete,nontrivial,independent,dependent,pair]

theorem prefixComplete_pure_pair (paired : ¬ ready.ranks.independent j {i}) :
    prefixComplete ready (j := j) (i := i) (s := s) = false := by
  simp [prefixComplete,paired]

theorem prefixComplete_trivial (trivial : ¬ 1 < ready.ranks.dim j) :
    prefixComplete ready (j := j) (i := i) (s := s) = false := by
  simp [prefixComplete,trivial]

theorem prefixCase (outside : j ∉ s) (fresh : i ∉ s) (different : i ≠ j)
    (nontrivial : 1 < ready.ranks.dim j)
    (unpaired : ∀ t,t ≠ j → ready.ranks.rank {j,t} ≠ 1) : PrefixCase ready (j := j) (i := i) (s := s) := by
  rcases ready.ranks.either j s outside with independent|dependent
  · have outside' : j ∉ insert i s := by simp [different.symm,outside]
    rcases ready.ranks.either j (insert i s) outside' with later|changed
    · exact .remains independent later
    · obtain ⟨same,other,_⟩ := ready.ranks.exchange nontrivial fresh different independent changed
      have pair := (ready.ranks.pair nontrivial different).resolve_right
        (fun h => unpaired i different (by simpa [Finset.pair_comm] using h.2))
      exact .change independent changed same other pair
  · exact .already dependent

/-- The previously dependent prefix has the full contraction image
used in the already-paired branch of the center construction. -/
theorem prefix_already_geometry (outside : j ∉ s) (nontrivial : 1 < ready.ranks.dim j)
    (dependent : ready.ranks.dependent j s) :
    Function.Surjective (contraction (reduced f ((Bundle.view D s).add j outside))) :=
  ready.surjective (Bundle.view D s) outside nontrivial dependent

/-- When independence persists, both the old and extended marginals
have the product form needed for the scalar center. -/
theorem prefix_remains_geometry (outside : j ∉ s) (different : i ≠ j)
    (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j s)
    (later : ready.ranks.independent j (insert i s)) :
    let outside' : j ∉ insert i s := by simp [different.symm,outside]
    reduced f ((Bundle.view D s).add j outside) =
        reduced f (Bundle.one D j) ⊗ₖ reduced f (Bundle.view D s) ∧
      reduced f ((Bundle.view D (insert i s)).add j outside') =
        reduced f (Bundle.one D j) ⊗ₖ reduced f (Bundle.view D (insert i s)) := by
  exact ⟨ready.product (Bundle.view D s) outside nontrivial old,
    ready.product (Bundle.view D (insert i s)) (by simp [different.symm,outside]) nontrivial later⟩

/-- At the change the old prefix and the new position are separately
independent of j, while the enlarged marginal has full contraction. -/
theorem prefix_change_geometry (outside : j ∉ s) (different : i ≠ j)
    (nontrivial : 1 < ready.ranks.dim j)
    (old : ready.ranks.independent j s) (pair : ready.ranks.independent j {i})
    (changed : ready.ranks.dependent j (insert i s)) :
    let outside' : j ∉ insert i s := by simp [different.symm,outside]
    let pairOutside : j ∉ ({i} : Finset I) := by simp [different.symm]
    reduced f ((Bundle.view D s).add j outside) =
        reduced f (Bundle.one D j) ⊗ₖ reduced f (Bundle.view D s) ∧
      reduced f ((Bundle.one D i).add j pairOutside) =
        reduced f (Bundle.one D j) ⊗ₖ reduced f (Bundle.one D i) ∧
      Function.Surjective (contraction (reduced f ((Bundle.view D (insert i s)).add j outside'))) := by
  exact ⟨ready.product (Bundle.view D s) outside nontrivial old,
    ready.product (Bundle.one D i) (by simp [different.symm]) nontrivial pair,
    ready.surjective (Bundle.view D (insert i s)) (by simp [different.symm,outside]) nontrivial changed⟩

end Holant.Pauli.Change
