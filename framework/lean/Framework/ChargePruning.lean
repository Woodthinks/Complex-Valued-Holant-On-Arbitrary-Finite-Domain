import Framework.ChargeRank

/-! Coefficient deletion on closed networks. Positive and negative
charge both occur for every vertex in a contributing expansion term. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Letters
open Spaces Charge
open scoped Classical
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable (S : Letters D I) (F : Alphabet D)

def prune (i : F.Label) : Table D (Fin (F.degree i)) :=
  ∑ x : Fin (F.degree i) → I, (if S.Live F x then S.read x (F.table i) else 0) • S.word x

theorem prune_read (i : F.Label) (x : Fin (F.degree i) → I) :
    S.read x (S.prune F i) = if S.Live F x then S.read x (F.table i) else 0 := by
  rw [prune,map_sum,Finset.sum_eq_single_of_mem x (Finset.mem_univ _) ?_]
  · rw [map_smul,S.delta,ite_eq_left rfl,smul_eq_mul,mul_one]
  intro y _ k
  rw [map_smul,S.delta,ite_eq_right (Ne.symm k),smul_zero]

theorem bare : S.prune F none = F.table none := by
  rw [prune]
  refine Eq.trans ?_ (S.expand (F.table none))
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases k : S.read x (F.table none)=0
  · simp [k]
  have z : total S.τ x=0 := wire x k
  have m : S.Live F x := by rw [Live,z,neg_zero];exact ⟨(S.charges F).zero_mem,(S.charges F).zero_mem⟩
  rw [ite_eq_left m]

variable (G : Diagram F Empty)

theorem survive (x : Choice G.graph (I := I))
    (k : S.gates G.graph F.table x*S.gains G.graph x ≠ 0) (v : Fin G.vertices) :
    S.Live F (x v) := by
  have m (a) : total S.τ (x a) ∈ S.charges F :=
    label_charge _ _ _ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul k) _ (Finset.mem_univ a))
  have e := flow G.graph x (right_ne_zero_of_mul k)
  have z : (∑ u, total S.τ (x u)) = 0 := by rw [e];simp [total]
  refine ⟨m v,?_⟩
  have r := Finset.sum_erase_eq_sub (f := fun a => total S.τ (x a)) (Finset.mem_univ v)
  rw [z,zero_sub] at r
  rw [← r]
  exact (S.charges F).sum_mem (fun _ _ => m _)

theorem same_term (x : Choice G.graph (I := I)) :
    S.gates G.graph (S.prune F) x*S.gains G.graph x =
      S.gates G.graph F.table x*S.gains G.graph x := by
  by_cases h : S.gates G.graph F.table x*S.gains G.graph x=0
  · rw [h]
    by_contra b
    have k := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul b)
    suffices S.gates G.graph F.table x*S.gains G.graph x ≠ 0 from this h
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) (right_ne_zero_of_mul b)
    intro v m
    have t := k v m
    rw [S.prune_read] at t
    split at t
    · exact t
    exact (t rfl).elim
  apply congrArg (· * _)
  exact Finset.prod_congr rfl fun v _ => (S.prune_read _ _ _).trans
    (ite_eq_left (S.survive F G x h v))

theorem deletion : G.graph.eval (S.prune F) = G.eval := by
  unfold Diagram.eval
  rw [S.summands,S.summands]
  exact Finset.sum_congr rfl fun x _ => by rw [S.same_term]

end Holant.Framework.Letters
