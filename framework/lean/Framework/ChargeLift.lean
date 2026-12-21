import Framework.LetterPairs

/-! The constructive direction of the support theorem. Only coordinate
projections in the span are required. No projection oracle is used. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
variable {D I A B : Type} [Fintype D] [Fintype I] [DecidableEq D]
variable {S : Letters D I} {F : Alphabet D} [Fintype A] [Fintype B]

theorem Projectors.remove (p : S.Projectors F) {x : A → I} {y : B → I}
    (h : S.Has F (Sum.elim x (pairs S.τ y))) : S.Has F x := by
  classical
  let v := pairs S.τ y
  have m : S.Has F (Sum.elim (S.τ ∘ v) x) := by
    have k : S.Has F (Sum.elim v x) :=
      h.reorder (Equiv.sumComm _ _) (by funext i;cases i <;> rfl)
    have e : (Sum.elim (S.τ ∘ v) x) ∘ Equiv.sumCongr (Equiv.sumComm B B)
        (Equiv.refl A) = Sum.elim v x := by
      funext i
      rcases i with ((a|a)|a)
      · exact S.inv _
      · rfl
      · rfl
    exact k.reorder _ e
  rw [Has,word_concat] at m
  apply Spaces.erase m (p.free_pairs y)
  rw [pair_read,delta,ite_eq_left rfl,mul_one]
  exact S.scale_ne _

theorem Projectors.isolate (p : S.Projectors F) [DecidableEq A] {x : A → I}
    {f : Table D A} (m : f ∈ on F _) (n : S.read x f ≠ 0) : S.Has F x := by
  have e := p.free_pairs x
  have d : S.Has F (Sum.elim (S.τ ∘ x) x) :=
    e.reorder (Equiv.sumComm _ _) (by funext i;cases i <;> rfl)
  rw [Has,word_concat] at d
  have g := apply_mem m d
  have k : Spaces.apply f (Spaces.prod (S.word (S.τ ∘ x)) (S.word x)) =
      (S.scale x * S.read x f) • S.word x := by
    funext u
    rw [← S.pair_read]
    simp only [Spaces.apply,Spaces.prod,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rfl
  rw [k] at g
  exact ((on _ _).smul_mem_iff (mul_ne_zero (S.scale_ne _) n)).mp g

variable [DecidableEq I]

theorem Projectors.shift (p : S.Projectors F) {x : A → I} {y : B → I}
    (m : S.Has F x) (e : total S.τ x=total S.τ y) : S.Has F y := by
  obtain ⟨_,_,u,_,t,k⟩ := padding S.inv e
  exact p.remove ((m.append (p.free_pairs u)).reorder t k)

def charges (S : Letters D I) (F : Alphabet D) : AddSubmonoid (Charge.Group I) :=
  AddSubmonoid.closure {c | ∃ (i : Fin F.count) (x : Fin (F.arity i) → I),
    S.read x (F.entry i) ≠ 0 ∧ total S.τ x=c}

omit [DecidableEq D] in
theorem generator {i : Fin F.count} {x : Fin (F.arity i) → I}
    (h : S.read x (F.entry i) ≠ 0) : total S.τ x ∈ S.charges F :=
  AddSubmonoid.subset_closure ⟨_,_,h,rfl⟩

theorem Projectors.word_exists (p : S.Projectors F) {c : Charge.Group I} (h : c ∈ S.charges F) :
    ∃ (A : Type) (_ : Fintype A) (x : A → I), S.Has F x ∧ total S.τ x=c := by
  induction h using AddSubmonoid.closure_induction with
  | zero =>
    exact ⟨Empty,inferInstance,Empty.elim,vacuum _ _ _,by simp [total]⟩
  | mem _ m =>
    obtain ⟨i,x,n,e⟩ := m
    exact ⟨_,inferInstance,x,p.isolate (label F i) n,e⟩
  | add _ _ _ _ a b =>
    obtain ⟨A,t,x,g,rfl⟩ := a
    obtain ⟨B,u,y,k,rfl⟩ := b
    exact ⟨_,inferInstance,_,g.append k,concat _ _ _⟩

theorem Projectors.lift (p : S.Projectors F) {x : A → I}
    (h : total S.τ x ∈ S.charges F) : S.Has F x := by
  obtain ⟨_,_,_,m,e⟩ := p.word_exists h
  exact p.shift m e

end Holant.Framework.Letters
