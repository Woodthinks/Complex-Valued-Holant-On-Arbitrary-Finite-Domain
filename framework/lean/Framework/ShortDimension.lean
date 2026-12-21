import Framework.PartialRanks
import Framework.ShortMetric
import Framework.Factor

/-! The length-one contribution has dimension d − 2 rank N + rank N². The additive identity avoids any truncated subtraction. -/
set_option autoImplicit false
set_option maxHeartbeats 1210000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]

theorem dimension :
    Fintype.card (Short J)+2*(shift J).rank=Fintype.card D + ((shift J)^2).rank := by
  obtain ⟨u,v,t⟩ := ranks (adjacent J)
  rw [target,size] at u
  rw [source,size] at v
  rw [source,target,intersection] at t
  let P (x : D) := J.a x < J.w x
  let Q (x : D) := 0 < J.a x
  let _ : DecidablePred P := fun x => inferInstanceAs (Decidable (J.a x < J.w x))
  let _ : DecidablePred Q := fun x => inferInstanceAs (Decidable (0 < J.a x))
  have z := Finset.card_union_add_card_inter (Finset.univ.filter P) (Finset.univ.filter Q)
  rw [← Finset.filter_or,t,u,v] at z
  have e : (Finset.univ.filter (fun x => ¬(P x ∨ Q x))).card=Fintype.card (Short J) := by
    unfold Short
    rw [Fintype.card_subtype]
    congr 1
    ext x
    have := J.bounded x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,P,Q]
    omega
  have k := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => P x ∨ Q x)
  rw [e,Finset.card_univ] at k
  omega

theorem decreases (t : shift J≠0) : Fintype.card (Short J)<Fintype.card D := by
  have p := dimension J
  have a : (shift J).rank≠0 := fun e => t ((Rank.zero_iff _).mp e)
  have b := Matrix.rank_mul_le_left (shift J) (shift J)
  rw [← pow_two] at b
  omega

end Holant.Framework.Sliding
