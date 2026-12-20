import Holant.ClassicalUniformPrefixMonotone

/-! Exactly one change occurs along each ordered chain. For a paired
slot it is the step inserting its partner. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f) {j i : I} {s t : Finset I}


def Ready.unpairedSlot (j : I) : Prop :=
  1 < ready.ranks.dim j ∧ ∀ k, k ≠ j → ready.ranks.rank {k,j} ≠ 1

def Ready.prefixSeen (j : I) (s : Finset I) : Prop :=
  ready.unpairedSlot j ∧ ready.ranks.dependent j s

theorem Ready.prefix_start (j : I) : ¬ ready.prefixSeen j ∅ := by
  rintro ⟨⟨nontrivial,_⟩,dependent⟩
  exact independent_not_dependent ready nontrivial (ready.ranks.independent_empty j) dependent

theorem Ready.prefix_end (j : I) : ready.prefixSeen j ({j} : Finset I)ᶜ ↔ ready.unpairedSlot j :=
  ⟨fun h => h.1,fun h => ⟨h,ready.ranks.full_dependent j⟩⟩

theorem Ready.partner_absent (nontrivial : 1 < ready.ranks.dim j)
    (before : ready.ranks.independent j s) (outside : j ∉ insert i s)
    (after : ready.ranks.dependent j (insert i s)) (pair : ready.ranks.independent j {i}) :
    ready.unpairedSlot j := by
  refine ⟨nontrivial,fun k ne => ?_⟩
  have independent : ready.ranks.independent j {k} := by
    by_cases ki : k = i
    · exact ki.symm ▸ pair
    by_cases ks : k ∈ s
    · exact ready.independent_down nontrivial (fun z => outside (Finset.mem_insert_of_mem z))
        (Finset.singleton_subset_iff.mpr ks) before
    exact ready.independent_down nontrivial (by simp)
      (Finset.singleton_subset_iff.mpr (by simp [ne,ki,ks]))
      (ready.dependent_complement outside after)
  have grows := ready.ranks.grows nontrivial independent
  rw [Finset.pair_comm] at grows
  intro pure
  rw [pure] at grows
  exact (ready.ranks.positive _).not_ge (Nat.lt_one_iff.mp grows).le

theorem Ready.prefix_advance (outside : j ∉ insert i s) (ne : i ≠ j) :
    let pulse := prefixComplete ready (j := j) (i := i) (s := s) = true
    (ready.prefixSeen j (insert i s) ↔ ready.prefixSeen j s ∨ pulse) ∧
      (ready.prefixSeen j s → ¬pulse) := by
  have miss : j ∉ s := fun z => outside (Finset.mem_insert_of_mem z)
  simp only [prefixComplete,decide_eq_true_eq]
  refine ⟨⟨fun h => ?_,?_⟩,?_⟩
  · rcases ready.ranks.either j s miss with old|old
    · have pair := (ready.ranks.pair h.1.1 ne).resolve_right (fun e => h.1.2 i ne e.2)
      exact .inr ⟨h.1.1,old,h.2,pair⟩
    exact .inl ⟨h.1,old⟩
  · rintro (h|⟨nontrivial,old,dependent,pair⟩)
    · exact ⟨h.1,ready.dependent_up h.1.1 outside (Finset.subset_insert _ _) h.2⟩
    exact ⟨ready.partner_absent nontrivial old outside dependent pair,dependent⟩
  · rintro h ⟨nontrivial,old,_,_⟩
    exact independent_not_dependent ready nontrivial old h.2

end Holant.Pauli.Change
