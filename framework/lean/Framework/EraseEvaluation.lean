import Framework.WordErasure

/-! Incompatible diagrams vanish. For compatible diagrams extension by the blank state identifies every summand on the erased data graph with its padded summand. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open OddLift Structure

variable {I V E D : Type} {r t : I → ℕ} {l : V → I}
variable (p : Layout (r+t) l E) {a : E → Bool}

theorem packed_port (c : Compatible p a) (z : Used a → D) (v : V) :
    (wiring p).port (extendState a z) Empty.elim v =
      mark (t (l v)) ((wiring (erase c)).port z Empty.elim v) := by
  funext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r (l v)) (n := t (l v))).surjective i
  cases j with
  | inl j =>
    erw [marked]
    change extendState a z (occupied p ⟨v,j⟩).1=some (z (link c ⟨v,j⟩).1)
    rw [extendState,dite_eq_left (c.data _)]
    rfl
  | inr j =>
    erw [spare]
    change extendState a z (vacant p ⟨v,j⟩).1=none
    rw [extendState,dite_eq_right (by rw [c.blank];decide)]

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] (f : (i : I) → Tensor D (r i))

theorem erased (c : Compatible p a) :
    (wiring p).eval (weights f t) Empty.elim=(wiring (erase c)).eval f Empty.elim := by
  symm
  apply Fintype.sum_of_injective (extendState a) injection
  · intro y k
    by_contra h
    exact k (image _ (forced (color p f h) c))
  intro z
  apply Finset.prod_congr rfl
  intro v _
  change f (l v) _ = padded (t (l v)) (f (l v)) ((wiring p).port (extendState a z) Empty.elim v)
  erw [packed_port p c,padded_mark]

theorem incompatible (h : ¬ ∃ b, Compatible p b) :
    (wiring p).eval (weights f t) Empty.elim=0 := by
  apply Finset.sum_eq_zero
  intro y _
  by_contra k
  exact h ⟨_,color p f k⟩

end Holant.Framework.Plans
