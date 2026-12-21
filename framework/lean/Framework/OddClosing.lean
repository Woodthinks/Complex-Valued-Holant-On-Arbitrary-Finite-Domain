import Framework.SpanTest

/-! Independent binary caps give an ordinary unary precisely when the multilinear test is nonzero on the span. Full span isolates a nonzero coefficient by point masses. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Caps
open Spaces

variable {D B I A : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable (f : Table D ((I × B) ⊕ A))

theorem test :
    (∃ g : I → Table D B, (∀ i, g i ∈ on F B) ∧ close f g ≠ 0) ↔
    ∃ G : I → Diagram F B, close f (fun i => (G i).eval) ≠ 0 := by
  constructor
  · rintro ⟨g,h,t⟩
    obtain ⟨J,a,c,G,e⟩ := expansion f g h
    obtain ⟨x,k⟩ := Function.ne_iff.mp t
    change close f g x≠0 at k
    rw [e] at k
    obtain ⟨j,_,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
    exact ⟨G j,fun u => (right_ne_zero_of_mul w) (congrFun u x)⟩
  rintro ⟨G,h⟩
  exact ⟨_,fun i => diagram (G i),h⟩

theorem full (u : f≠0) (h : on F B=⊤) :
    ∃ G : I → Diagram F B, close f (fun i => (G i).eval) ≠ 0 := by
  obtain ⟨a,t⟩ := Function.ne_iff.mp u
  let z : I × B → D := a ∘ Sum.inl
  let x : A → D := a ∘ Sum.inr
  let g (i : I) (v : B → D) : ℂ := if v=(fun b => z (i,b)) then 1 else 0
  apply (test f).mp
  refine ⟨g,by rw [h];exact fun _ => Submodule.mem_top,?_⟩
  intro e
  have r := congrFun e x
  rw [close,Finset.sum_eq_single z] at r
  · have w : Sum.elim z x=a := by funext y;cases y <;> rfl
    apply t
    simpa [g,w] using r
  · intro v _ k
    obtain ⟨⟨i,b⟩,s⟩ := Function.ne_iff.mp k
    have l : (fun b => v (i,b))≠(fun b => z (i,b)) := fun c => s (congrFun c b)
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right l))
  simp

theorem diagram_test (C : Diagram F ((I × B) ⊕ A)) :
    (∃ g : I → Table D B, (∀ i, g i ∈ on F B) ∧ close C.eval g≠0) ↔
    ∃ G : I → Diagram F B, (Glue.install G C).eval ≠ 0 := by
  rw [test]
  apply exists_congr
  intro G
  rw [show (Glue.install G C).eval=close C.eval (fun i => (G i).eval) from
    funext fun x => Glue.install_eval _ _ x]

omit [Fintype B] [DecidableEq B] in
theorem odd_input (i : Fin F.count)
    (p : Fin (F.arity i) ≃ (I × Bool) ⊕ Unit)
    (u : F.entry i≠0) (h : on F Bool=⊤) :
    ∃ H : Diagram F Unit, H.eval≠0 := by
  let C := Structure.singleDiagram F i p
  have t : C.eval≠0 := by
    intro a
    apply u
    funext x
    have k := congrFun a (x ∘ p.symm)
    rw [Structure.singleDiagram_eval] at k
    simpa [Function.comp_def] using k
  obtain ⟨G,e⟩ := (diagram_test C).mp ((test C.eval).mpr (full C.eval t h))
  exact ⟨_,e⟩

end Holant.Framework.Caps
