import Holant.ClassicalCut

/-!
# Recognition of terminal matched cuts by their ranks

A rank equality forces the natural injection from the paired indices
into all combinations of the marginal indices to be onto. Thus there
is just one summand and the repeated factor has dimension one.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace MatchedSpace

open Matrix Channel
open scoped Classical

theorem singleton_factors {I : Type} [Fintype I] (A B C : I → Type)
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (C i)]
    (a : ∀ i, A i) (b : ∀ i, B i) (c : ∀ i, C i)
    (h : Fintype.card (Σ i, B i × C i) =
      Fintype.card (Σ i, A i × B i) * Fintype.card (Σ i, A i × C i)) :
    Subsingleton I ∧ ∀ i, Subsingleton (A i) := by
  let F : (Σ i, B i × C i) → (Σ i, A i × B i) × (Σ i, A i × C i) :=
    fun x => (⟨x.1, a x.1, x.2.1⟩,⟨x.1, a x.1, x.2.2⟩)
  have hi : Function.Injective F := by
    rintro ⟨i,u,v⟩ ⟨j,w,x⟩ e
    have q : i = j := congrArg (fun y => y.1.1) e
    subst j
    simpa [F] using e
  have hg := ((Fintype.bijective_iff_injective_and_card F).mpr
    ⟨hi,by rw [Fintype.card_prod]; exact h⟩).2
  have e (x : (Σ i, A i × B i) × (Σ i, A i × C i)) :
      x.1.1 = x.2.1 ∧ x.1.2.1 = a x.1.1 := by
    obtain ⟨z,rfl⟩ := hg x
    exact ⟨rfl,rfl⟩
  refine ⟨⟨fun i j => (e (⟨i,a i,b i⟩,⟨j,a j,c j⟩)).1⟩, fun i => ⟨fun x y => ?_⟩⟩
  exact (e (⟨i,x,b i⟩,⟨i,a i,c i⟩)).2.trans (e (⟨i,y,b i⟩,⟨i,a i,c i⟩)).2.symm

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem terminal_of_ratio {R : Op (X × Y)} (hm : Matched R)
    (h : R.rank = (left R).rank * (right R).rank ∨
      (right R).rank = (left R).rank * R.rank) : Terminal R := by
  obtain ⟨M,rfl⟩ := hm
  obtain ⟨i⟩ := amplitude_nonempty M.p
  let a := fun j => Classical.choice (amplitude_nonempty (M.eta j))
  let b := fun j => Classical.choice (amplitude_nonempty (M.beta j))
  let c := fun j => Classical.choice (amplitude_nonempty (M.theta j))
  rw [state_rank, left_rank, right_rank] at h
  rcases h with h|h
  · obtain ⟨hs,he⟩ := singleton_factors M.A M.B M.C a b c h
    exact ⟨M,rfl,hs,i,.inl (he i)⟩
  have eq : Fintype.card M.AB = Fintype.card (Σ j, M.B j × M.A j) := by
    simp only [Blocks.AB,Fintype.card_sigma,Fintype.card_prod,mul_comm]
  rw [eq] at h
  obtain ⟨hs,he⟩ := singleton_factors M.B M.A M.C b a c h
  exact ⟨M,rfl,hs,i,.inr (he i)⟩

end MatchedSpace

end Holant.Pauli

