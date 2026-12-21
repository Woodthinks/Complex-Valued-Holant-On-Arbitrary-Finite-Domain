import Framework.WordDecoder

/-! Connecting the suffix port of the splitter to the shorter decoder expresses the word test as a product of the first-letter test and the shorter word test. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Glue

variable {D : Type} {m : ℕ} [Fintype D] [DecidableEq D]
variable (F : Alphabet D) (K : Alphabet (Word D m)) (a : 0<m) (i : Step m)

omit [Fintype D] [DecidableEq D] in
theorem agrees (x : Place (nextSize i) → D) (y : Place (nextSize i) → Word D m) :
    y=single D a ∘ x ↔
      y 0=single D a (x 0) ∧ tail i y=single D a ∘ tail i x := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨h,t⟩
  funext j
  cases j using Fin.cases with
  | zero => exact h
  | succ j => exact congrFun t j

theorem step_value (x : Place (nextSize i) → D) (y : Place (nextSize i) → Word D m)
    (H : Diagram K (Unit ⊕ Place i.val)) (h : ∀ (z : Place i.val → D) (t : Place i.val → Word D m),
      H.eval (Sum.elim (fun _ => ⟨i.val,z⟩) t)=if t=single D a ∘ z then 1 else 0) :
    (∑ z : Word D m, (gate3 i F).value (Sum.elim (fun _ => ⟨nextSize i,x⟩)
      (Sum.elim (fun _ => y 0) (fun _ => z))) * H.eval (Sum.elim (fun _ => z) (tail i y))) =
        if y=single D a ∘ x then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem (⟨i.val,tail i x⟩ : Word D m) (Finset.mem_univ _)]
  · rw [detector i F a,h]
    by_cases u : y 0=single D a (x 0) <;> simp [agrees a i,u]
  intro z _ t
  rw [detector i F a,ite_eq_right (fun h => t h.2),zero_mul]

def Supplies := ∀ j : Step m, ∃ G : Diagram K (Unit ⊕ Unit ⊕ Unit), G.eval=(gate3 j F).value

theorem induction_step (g : Supplies F K) (u : Decodes K a i.val) :
    Decodes K a (nextSize i) := by
  obtain ⟨G,b⟩ := g i
  obtain ⟨H,h⟩ := u
  refine ⟨rename (join (rename G rotate) H) (prepend i),fun x y => ?_⟩
  rw [eval_rename,eval_join,← (Equiv.funUnique Unit (Word D m)).symm.sum_comp]
  refine Eq.trans ?_ (step_value F K a i x y H h)
  apply Finset.sum_congr rfl
  intro z _
  rw [eval_rename,b]
  apply congrArg₂ (· * ·)
  · apply congrArg (gate3 i F).value
    funext u
    rcases u with u|u|u <;> rfl
  apply congrArg H.eval
  funext u
  cases u <;> rfl

theorem decoders (g : Supplies F K) (j : Fin m) : Decodes K a j := by
  obtain ⟨j,u⟩ := j
  induction j with
  | zero => exact base K a
  | succ j h =>
    have t : j<m := by omega
    exact induction_step F K a ⟨⟨j,t⟩,u⟩ g (h t)

end Holant.Framework.Packing
