import Mathlib.Data.Fintype.Option
import Framework.ChargeLift
import Framework.BudgetPair

/-! Exact cost of the operations that change a word without changing
its charge. Each projector has cost zero in the supplied menu. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
variable {D I A B : Type} [Fintype D] [Fintype I] [DecidableEq D]
variable {S : Letters (D × D) I} {F : Alphabet D} {free : Set (Diagram F Bool)} {n k : ℕ} [Fintype A] [Fintype B]

def Paid (S : Letters (D × D) I) (free : Set (Diagram F Bool)) (n : ℕ) (x : A → I) := S.word x ∈ Cost.layer free n A

theorem Paid.reorder {x : A → I} {y : B → I} (h : S.Paid free n x) (e : A ≃ B)
    (t : y ∘ e=x) : S.Paid free n y := by
  have g := Cost.rename_mem h e
  have r : (fun u : B → D × D => S.word x (u ∘ e)) = S.word y := by
    funext u
    rw [← t]
    exact e.prod_comp (fun i => S.U (u i) (y i))
  rw [r] at g
  exact g

theorem Paid.append {x : A → I} {y : B → I} (h : S.Paid free n x) (t : S.Paid free k y) :
    S.Paid free (n+k) (Sum.elim x y) := by
  rw [Paid,word_concat]
  exact Cost.product h t

def Free (S : Letters (D × D) I) (free : Set (Diagram F Bool)) : Prop :=
  ∀ i, S.Paid free 0 (fun j : Bool => if j then S.τ i else i)

theorem vacant (S : Letters (D × D) I) (free : Set (Diagram F Bool)) [IsEmpty A] (x : A → I) :
    S.Paid free 0 x := by
  rw [Paid,show S.word x=1 by ext; simp [word]]
  exact Cost.empty_layer _ _

theorem Free.free_pairs (p : S.Free free) (x : A → I) :
    S.Paid free 0 (pairs S.τ x) := by
  revert x
  apply Fintype.induction_empty_option (P := fun X _ => ∀ y : X → I, S.Paid free 0 (pairs S.τ y))
  case of_equiv =>
    intro A B _ e t
    let _ := Fintype.ofEquiv B e.symm
    intro x
    refine (t (x ∘ e)).reorder (Equiv.sumCongr e e) ?_
    funext a;cases a <;> rfl
  case h_empty => exact fun _ => vacant _ _ _
  case h_option =>
    intro A _ t x
    refine ((p (x none)).append (t (x ∘ some))).reorder (prepend A) ?_
    funext a
    rcases a with ((_|_)|(_|_)) <;> rfl

theorem Free.remove (p : S.Free free) {x : A → I} {y : B → I}
    (h : S.Paid free k (Sum.elim x (pairs S.τ y))) : S.Paid free k x := by
  classical
  let v := pairs S.τ y
  have m : S.Paid free k (Sum.elim (S.τ ∘ v) x) := by
    have k : S.Paid free k (Sum.elim v x) :=
      h.reorder (Equiv.sumComm _ _) (by funext i;cases i <;> rfl)
    have e : (Sum.elim (S.τ ∘ v) x) ∘ Equiv.sumCongr (Equiv.sumComm B B)
        (Equiv.refl A) = Sum.elim v x := by
      funext i
      rcases i with ((a|a)|a)
      · exact S.inv _
      · rfl
      · rfl
    exact k.reorder _ e
  rw [Paid,word_concat] at m
  apply Cost.erase m (p.free_pairs y)
  rw [pair_read,delta,ite_eq_left rfl,mul_one]
  exact S.scale_ne _

theorem Free.isolate (p : S.Free free) [DecidableEq A] {x : A → I}
    {f : Table (D × D) A} (m : f ∈ Cost.layer free k _) (n : S.read x f ≠ 0) : S.Paid free k x := by
  have e := p.free_pairs x
  have d : S.Paid free 0 (Sum.elim (S.τ ∘ x) x) :=
    e.reorder (Equiv.sumComm _ _) (by funext i;cases i <;> rfl)
  rw [Paid,word_concat] at d
  have g := Cost.apply_mem m d
  have eq : Spaces.apply f (Spaces.prod (S.word (S.τ ∘ x)) (S.word x)) =
      (S.scale x * S.read x f) • S.word x := by
    funext u
    rw [← S.pair_read]
    simp only [Spaces.apply,Spaces.prod,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rfl
  rw [eq] at g
  exact ((Cost.layer free (k+0) _).smul_mem_iff (mul_ne_zero (S.scale_ne _) n)).mp g

variable [DecidableEq I]

theorem Free.shift (p : S.Free free) {x : A → I} {y : B → I}
    (m : S.Paid free k x) (e : total S.τ x=total S.τ y) : S.Paid free k y := by
  obtain ⟨_,_,u,_,t,k⟩ := padding S.inv e
  exact p.remove ((m.append (p.free_pairs u)).reorder t k)

end Holant.Framework.Letters
