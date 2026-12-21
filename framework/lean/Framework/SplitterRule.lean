import Framework.SplitterOrder

/-! For a specified incoming word the coefficient of a splitter is one at the unique ordered collection of outgoing subwords and zero elsewhere. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {D P : Type} {m : ℕ} (F : Alphabet D) (j : Fin m)
variable (b : P → Fin m) (e : Place j ≃ Letters b)

def out (x : Place j → D) := write b (x ∘ e.symm)

def copy (x : Place j → D) : Letters (dual j b) → D :=
  (Sum.elim x x) ∘ (twice j b e).symm

theorem before (x : Place j → D) (k : Place j) :
    copy j b e x ⟨.inl (),k⟩=x k := by
  rw [← first j b e k,copy,Function.comp_apply,Equiv.symm_apply_apply];rfl

theorem after (x : Place j → D) (u : P) (k : Place (b u)) :
    copy j b e x ⟨.inr u,k⟩=x (e.symm ⟨u,k⟩) := by
  suffices h : ∀ i : Letters b, copy j b e x ⟨.inr i.1,i.2⟩=x (e.symm i) from h ⟨u,k⟩
  intro i
  obtain ⟨t,rfl⟩ := e.surjective i
  rw [← rest j b e t,copy,Function.comp_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply];rfl

theorem correct (x : Place j → D) :
    write (dual j b) (copy j b e x)=Sum.elim (fun _ => ⟨j,x⟩) (out j b e x) := by
  funext p
  rcases p with ⟨⟩|p
  · exact congrArg (Sigma.mk j) (funext (before j b e x))
  exact congrArg (Sigma.mk (b p)) (funext (after j b e x p))

variable [Fintype P] [DecidableEq D]

theorem one_output (x : Place j → D) :
    (splitter F j b e).value (Sum.elim (fun _ => ⟨j,x⟩) (out j b e x))=1 := by
  rw [← correct]
  erw [Box.read]
  refine Finset.prod_eq_one (fun i _ => ?_)
  change (if copy j b e x (twice j b e (.inl i))=copy j b e x (twice j b e (.inr i)) then
    (1:ℂ) else 0)=1
  simp [copy];rfl

theorem only_output (x : Place j → D) (y : P → Word D m)
    (k : (splitter F j b e).value (Sum.elim (fun _ => ⟨j,x⟩) y)≠0) : y=out j b e x := by
  obtain ⟨z,h⟩ := (splitter F j b e).supported k
  rw [← h,(splitter F j b e).read] at k
  have u : (fun i => z (twice j b e (.inl i)))=x :=
    eq_of_heq (Sigma.mk.inj (congrFun h (.inl ()))).2
  have v (i : Place j) : z (twice j b e (.inr i))=x i := by
    have a : (if z (twice j b e (.inl i))=z (twice j b e (.inr i)) then
      (1:ℂ) else 0)≠0 := Finset.prod_ne_zero_iff.mp k i (Finset.mem_univ _)
    split at a
    next t => exact t.symm.trans (congrFun u i)
    contradiction
  have d : z=copy j b e x := by
    funext i
    obtain ⟨i,rfl⟩ := (twice j b e).surjective i
    rw [copy,Function.comp_apply,Equiv.symm_apply_apply]
    cases i with
    | inl s => exact congrFun u s
    | inr s => exact v s
  subst z
  erw [correct] at h
  exact funext fun i => (congrFun h (.inr i)).symm

end Holant.Framework.Packing
