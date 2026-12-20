import Holant.ClassicalUniformPrefixCases

/-! Independence for an actual state is downward closed. This uses
only a single nonzero block of the tensor-product marginal. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change
open Matrix Channel
open scoped Classical Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} (ready : Ready f) {j i : I} {s t : Finset I}


theorem Ready.independent_down (nontrivial : 1 < ready.ranks.dim j)
    (outside : j ∉ t) (subset : s ⊆ t) (ht : ready.ranks.independent j t) :
    ready.ranks.independent j s := by
  have missed : j ∉ s := fun z => outside (subset z)
  apply (ready.ranks.either j s missed).resolve_right
  intro dep
  have drop := ready.ranks.drops nontrivial dep
  rw [ready.pos ((Bundle.view D s).add j missed),ready.pos (Bundle.view D s),
    ready.smaller _ subset outside nontrivial ht] at drop
  let A := reduced f (Bundle.one D j)
  let B := reduced f (Bundle.view D s)
  obtain ⟨x,y,live⟩ : ∃ x y,A x y ≠ 0 := by
    by_contra! zero
    have vanish : A = 0 := by ext x y; exact zero x y
    have mass : trace A = 1 := reduced_trace _ _ ready.normalized
    rw [vanish,Matrix.trace_zero] at mass
    exact zero_ne_one mass
  have bound := Matrix.rank_submatrix_le (A ⊗ₖ B) (fun p => (x,p)) (fun q => (y,q))
  have eq : (A ⊗ₖ B).submatrix (fun p => (x,p)) (fun q => (y,q)) = A x y • B := by
    ext p q
    rfl
  rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero live)] at bound
  exact drop.not_ge bound

theorem Ready.dependent_up (nontrivial : 1 < ready.ranks.dim j)
    (outside : j ∉ t) (subset : s ⊆ t) (hs : ready.ranks.dependent j s) :
    ready.ranks.dependent j t := by
  apply (ready.ranks.either j t outside).resolve_left
  intro independent
  exact independent_not_dependent ready nontrivial
    (ready.independent_down nontrivial outside subset independent) hs

theorem Ready.dependent_complement (outside : j ∉ s) (hs : ready.ranks.dependent j s) :
    ready.ranks.independent j (insert j s)ᶜ := by
  have eq : insert j (insert j s)ᶜ = sᶜ := by
    ext x
    by_cases h : x = j
    · simp [h,outside]
    · simp [h]
  rw [Ranks.independent,eq,ready.ranks.pure,ready.ranks.pure]
  exact hs

theorem Ready.trivial_dependent (outside : j ∉ s) (trivial : ¬ 1 < ready.ranks.dim j) :
    ready.ranks.dependent j s := by
  have pos : 0 < ready.ranks.dim j := Fintype.card_pos
  have one : ready.ranks.dim j = 1 := by omega
  rcases ready.ranks.either j s outside with ind|dep
  · rw [Ranks.dependent,ind,one,one_mul,one_mul]
  exact dep

end Holant.Pauli.Change
