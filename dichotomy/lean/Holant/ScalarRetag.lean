import Holant.ScalarLocal

/-! The schedule can be chosen on numbered finite sets. The
splitting condition stated in terms of characters transports
along any injective renaming of the local labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)


variable {F Y J : Type} [Fintype F] [Fintype Y]
    {d : ℕ} {b : F → Y → J} {n : Option Y → Y → ℕ}

omit [∀ e,Fintype (L e)] in
theorem retag (e : E ≃ F) (x : X ≃ Y) (l : ∀ i,L i ↪ J)
    (ha : ∀ i v,b (e i) (x v) = l i (a i v)) (h : Samples b d n) :
    ∃ m, Samples a d m := by
  let m (t : Option X) (i : X) := n (t.map x) (x i)
  refine ⟨m,h.pos,fun t => ⟨?_,?_,?_⟩,?_⟩
  · rintro ⟨u,i⟩
    have hh := (h.schedule (t.map x)).1 ⟨u,x i⟩
    cases u <;> exact hh
  · intro u
    refine Eq.trans ?_ ((h.schedule (t.map x)).2.1 u)
    exact Fintype.sum_equiv x _ _ fun i => by cases u <;> rfl
  · intro i j
    have hh := (h.schedule (t.map x)).2.2 (e i) (l i j)
    change (∑ v, if b (e i) v = l i j then n (t.map x) v else 0) =
      (∑ v, if b (e i) v = l i j then n none v else 0) at hh
    rw [← x.sum_comp,← x.sum_comp (fun v => if b (e i) v = l i j then n none v else 0)] at hh
    simp only [ha,EmbeddingLike.apply_eq_iff_eq] at hh
    exact hh
  · intro R _ _ f
    obtain ⟨c,u,hu⟩ := h.resolve R (f ∘ x.symm)
    refine ⟨c,fun i j => u (e i) (l i j),fun v => ?_⟩
    have hv := hu (x v)
    rw [Function.comp_apply,Equiv.symm_apply_apply] at hv
    refine hv.trans (congrArg₂ (· + ·) ?_ (congrArg (c + ·) ?_))
    · symm
      apply Fintype.sum_equiv x
      intro i
      simp only [Pi.sub_apply,Incidence.integral,Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    · rw [← e.sum_comp]
      simp only [ha]

end Holant.PhaseFlow.Local
