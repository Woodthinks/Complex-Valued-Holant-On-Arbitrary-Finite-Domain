import Framework.SignAction

/-! An invariant four-port tensor is balanced. Its opposite marginals are diagonal, and joint reversal agrees with a permutation of the state names on every supported tuple. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Signs
open BinaryCode _root_.Holant.Directed

variable {D : Type} [DecidableEq D] {T : Four D} (h : Fixed T)

def pick (i j : D) : K := if i=j then 1 else 0

include h
omit [DecidableEq D] in
theorem parity {a i j k l} (n : loop T a i j k l ≠ 0) (p : D → K) :
    (p i+p j)+(p k+p l)=0 := by
  have t (i j k l : D) (q : T (Cover.args i j k l) ≠ 0) :
      (p i+p j)+(p k+p l)=0 := by
    have o := h.even _ q p
    rw [Fintype.sum_prod_type,Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool] at o
    change p l+p k+(p j+p i)=0 at o
    simpa only [add_comm,add_left_comm,add_assoc] using o
  cases a
  · exact t _ _ _ _ n
  rw [add_comm]
  exact t _ _ _ _ n

theorem reversed {a i j k l} (n : loop T a i j k l ≠ 0) :
    loop T a j i l k=loop T a i j k l := by
  obtain ⟨σ,s,t,u,v⟩ : ∃ σ : Equiv.Perm D, σ i=j ∧ σ j=i ∧ σ k=l ∧ σ l=k := by
    by_cases b : i=j
    · subst j
      have e : k=l := by
        by_contra r
        have w := parity h n (pick k)
        rw [CharTwo.add_self_eq_zero,zero_add] at w
        simp [pick,r] at w
      subst l
      exact ⟨1,rfl,rfl,rfl,rfl⟩
    have pair (x y : D) (q : x ≠ y) (e : loop T a x y k l ≠ 0) : x=k ∨ x=l := by
      by_contra! r
      have w := parity h e (pick x)
      simp [pick,q,r.1,r.2] at w
    have z : j=k ∨ j=l := by
      by_contra! r
      have w := parity h n (pick j)
      simp [pick,Ne.symm b,r.1,r.2] at w
    refine ⟨Equiv.swap i j,Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _,?_⟩
    rcases pair i j b n with rfl|rfl <;> rcases z with rfl|rfl <;> simp_all
  have f (x y z t : D) :
      T (Cover.args (σ x) (σ y) (σ z) (σ t))=T (Cover.args x y z t) := by
    rw [show Cover.args (σ x) (σ y) (σ z) (σ t)=σ ∘ Cover.args x y z t by
      funext ⟨p,q⟩;cases p <;> cases q <;> rfl]
    exact h.perm _ _
  cases a
  · change T (Cover.args j i l k)=T (Cover.args i j k l)
    simpa only [s,t,u,v] using f i j k l
  · change T (Cover.args l k j i)=T (Cover.args k l i j)
    simpa only [s,t,u,v] using f k l i j

theorem reverse (a i j k l) : loop T a j i l k=loop T a i j k l := by
  by_cases b : loop T a i j k l=0
  · by_cases m : loop T a j i l k=0
    · exact m.trans b.symm
    exact (reversed h m).symm
  exact reversed h b

theorem singleton_overlap (a i j k u v) (n : loop T a i k u v ≠ 0)
    (m : loop T a j k u v ≠ 0) : i=j := by
  have e := add_right_cancel (add_right_cancel
    ((parity h n (pick i)).trans (parity h m (pick i)).symm))
  by_contra l
  simp [pick,l] at e

theorem balanced [Fintype D] : Balanced T := by
  intro a i j
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [reverse h a j k v u,reverse h a i k v u]
  by_cases e : i=j
  · subst j;rfl
  by_cases n : loop T a i k v u=0
  · simp [n]
  have m : loop T a j k v u=0 := by
    by_contra g
    exact e (singleton_overlap h _ _ _ _ _ _ n g)
  simp [m]

end Holant.Framework.Signs
