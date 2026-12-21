import Framework.Distance
import Framework.BudgetBasis

/-! A charge from the binary code can be constructed using at most
the dimension of the code in original labels outside a fixed menu. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework
open Charge BinaryCode Structure Letters Module
variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem BinaryCode.short_sum {I : Type} [Fintype I] (s : Set (I → K))
    {v : I → K} (k : v ∈ Submodule.span K s) :
    ∃ t : Finset (I → K), (∀ u ∈ t, u ∈ s) ∧
      t.card ≤ finrank K (Submodule.span K s) ∧ ∑ u ∈ t, u=v := by
  classical
  obtain ⟨b,e,u,m⟩ := exists_linearIndependent K s
  rw [← u] at k ⊢
  have n : Set.range (fun y : b => y.val)=b := by ext; simp
  have r := finrank_span_eq_card m
  change finrank K (Submodule.span K (Set.range (fun y : b => y.val)))=_ at r
  rw [n] at r
  obtain ⟨c,w,l⟩ := (Submodule.mem_span_finset (s := b.toFinset)).mp (by simpa using k)
  refine ⟨b.toFinset.filter (fun y => c y=1),fun i h => e (by simpa using
    (Finset.mem_filter.mp h).1),?_,?_⟩
  · rw [r]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  rw [Finset.sum_filter,← l]
  exact Finset.sum_congr rfl fun i _ => by rcases bit (c i) with h|h <;> simp [h]

namespace Weyl
variable [Field D] {ψ : AddChar D ℂ} {g : D × D → Diagram F Bool}

def formed (h : ψ.IsPrimitive) (g : D × D → Diagram F Bool) (u : D × D → K) (k : ℕ) :=
  ∃ (A : Type) (_ : Fintype A) (x : A → D × D),
    (systemLetters h).Paid (Set.range g) k x ∧ (total mate x).2=u

theorem formed.append {h : ψ.IsPrimitive} {v w : D × D → K} {m n : ℕ}
    (a : formed h g v m) (b : formed h g w n) : formed h g (v+w) (m+n) := by
  obtain ⟨_,_,_,i,rfl⟩ := a
  obtain ⟨_,_,_,j,rfl⟩ := b
  exact ⟨_,inferInstance,_,i.append j,by rw [concat,Prod.snd_add]⟩

theorem formed.sum {h : ψ.IsPrimitive} (t : Finset (D × D → K))
    (k : ∀ y ∈ t, formed h g y 1) : formed h g (∑ y ∈ t, y) t.card := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.card_empty]
    exact ⟨Empty,inferInstance,Empty.elim,vacant _ _ _,by simp [total]⟩
  | insert i t a r =>
    rw [Finset.sum_insert a,Finset.card_insert_of_notMem a,add_comm i]
    exact (r (fun y z => k _ (Finset.mem_insert_of_mem z))).append (k _ (by simp))

theorem Menu.short [CharP D 2] (p : Menu ψ g) (h : ψ.IsPrimitive) {v} (k : v ∈ parityCode ψ F) :
    ∃ n ≤ finrank K (parityCode ψ F), formed h g v n := by
  obtain ⟨t,l,b,u⟩ := short_sum _ k
  refine ⟨t.card,b,?_⟩
  rw [← u]
  apply formed.sum
  intro y w
  obtain ⟨i,x,a,rfl⟩ := l _ w
  refine ⟨Fin (F.arity i),inferInstance,x,(p.free h).isolate (Cost.lift_input _ _) ?_,rfl⟩
  have t := coordinate h (F.entry i) x
  have q : (Fintype.card D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact t.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero q)) a)

end Weyl
end Holant.Framework
