import Framework.ChargeFlow

/-! A directed discrepancy between two word expansions. Internal contractions cancel it in pairs. Changes in the opposite direction contribute zero at a branching vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 825000
noncomputable section
namespace Holant.Framework.Late
open Letters

variable {D I : Type} [Fintype D] [Fintype I] (S : Letters D I)

structure Axis where
  u : I
  v : I
  moves : S.τ u ≠ u
  fixed : S.τ v = v

namespace Axis
variable {S} [DecidableEq I] (a : Axis S)

omit [DecidableEq I] in
theorem ne : a.u ≠ a.v := fun h => a.moves (by rw [h,a.fixed])

omit [DecidableEq I] in
theorem away : S.τ a.u ≠ a.v := by
  intro h
  have l := congrArg S.τ h
  rw [S.inv,a.fixed] at l
  exact a.ne l

def cost (i j : I) : ℤ :=
  if j=a.v then if i=a.u then 1 else if i=S.τ a.u then -1 else 0 else 0

theorem opposite (i j) : a.cost (S.τ i) (S.τ j) = -a.cost i j := by
  have q : S.τ j=a.v ↔ j=a.v := by
    rw [← S.inv.injective.eq_iff (a := j) (b := a.v),a.fixed]
  have r : S.τ i=a.u ↔ i=S.τ a.u :=
    ⟨fun h => by rw [← h,S.inv],fun h => by rw [h,S.inv]⟩
  simp only [cost,q,r,S.inv.injective.eq_iff]
  split_ifs <;> try norm_num
  all_goals exact (a.moves (by grind)).elim

theorem cost_equal (i) : a.cost i i=0 := by
  by_cases t : i=a.v
  · subst i
    simp [cost,a.ne.symm,a.away.symm]
  simp [cost,t]

theorem at_most (i j) : a.cost i j ≤ 1 := by unfold cost;split_ifs <;> decide

theorem charged (i j) : a.cost i j=1 ↔ i=a.u ∧ j=a.v := by
  unfold cost
  split_ifs <;> simp_all

def diff {B : Type} [Fintype B] (x y : B → I) : ℤ := ∑ i, a.cost (x i) (y i)

theorem bound {B : Type} [Fintype B] (x y : B → I) :
    a.diff x y ≤ Fintype.card B := by
  simpa [diff] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => a.cost (x i) (y i)) 1 (fun i _ => a.at_most _ _)

theorem sharp {B : Type} [Fintype B] {x y : B → I}
    (h : (Fintype.card B:ℤ) ≤ a.diff x y) :
    x=(fun _ => a.u) ∧ y=(fun _ => a.v) := by
  have p := (a.bound _ _).antisymm h
  have t (i : B) := (a.charged _ _).mp
    ((Finset.sum_eq_sum_iff_of_le (f := fun i => a.cost (x i) (y i)) (g := fun _ => (1:ℤ))
      (fun _ _ => a.at_most _ _)).mp (by simpa [diff] using p) i (Finset.mem_univ i))
  exact ⟨funext fun i => (t i).1,funext fun i => (t i).2⟩

variable {V E B L : Type} [Fintype V] [Fintype E] [Fintype B]
variable {r : L → ℕ} (G : Wiring r V E B)

theorem balance (x y : Choice G (I := I)) (s : S.gains G x ≠ 0) (t : S.gains G y ≠ 0) :
    (∑ b, a.diff (x b) (y b))=a.diff (outer G x) (outer G y) := by
  have h := G.pin.sum_comp (fun p => a.cost (pin G x p) (pin G y p))
  rw [Fintype.sum_sigma,Fintype.sum_sum_type,Fintype.sum_prod_type] at h
  have z (e) (p : e ∈ Finset.univ) :
      (∑ b, a.cost (pin G x (.inl (e,b))) (pin G y (.inl (e,b))))=0 := by
    rw [Fintype.sum_bool]
    change a.cost (endAt _ _ _ true) (endAt _ _ _ true)+
      a.cost (endAt _ _ _ false) (endAt _ _ _ false)=0
    rw [(S.rule _ _).mp (Finset.prod_ne_zero_iff.mp s e p),
        (S.rule _ _).mp (Finset.prod_ne_zero_iff.mp t e p),opposite,neg_add_cancel]
  rw [Finset.sum_eq_zero z,zero_add] at h
  simp only [pin,Equiv.symm_apply_apply] at h
  exact h

end Axis

end Holant.Framework.Late
