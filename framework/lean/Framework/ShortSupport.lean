import Framework.ChainEdges
import Framework.ChainBudget
import Framework.LoadVanishing

/-! Every individual nonzero term in the expansion with inverse edge metric uses only length-one Jordan chains. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
noncomputable section
namespace Holant.Framework.Sliding
open Bond Matrix Structure Realification
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E]
variable (f : (i : I) → Tensor D (r i))
variable (h : ∀ i, 2 ≤ r i → Slides (shift J) (f i))
variable (b : Branch G)
variable {M : Matrix D D ℂ} (m : shift J*M=M*(shift J)ᵀ)

include b h m

omit [DecidableEq E] in
theorem supported (x : E × Bool → D)
    (z : weight G f x * (∏ e, M (x (e,false)) (x (e,true))) ≠0) :
    ∀ p, J.w (x p)=0 := by
  apply vanish G (fun p => J.a (x p)) _ b
  · intro p
    obtain ⟨⟨v,i⟩,rfl⟩ := (ports G).surjective p
    rw [around,owner,Equiv.symm_apply_apply]
    have t := left_ne_zero_of_mul z
    rw [weight,Finset.prod_ne_zero_iff] at t
    exact budget J _ (h _ (b.1 v)) i (fun j => x (ports G ⟨v,j⟩)) (t v (Finset.mem_univ _))
  · rintro ⟨e,y⟩
    have a := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul z) e (Finset.mem_univ _)
    have k := lower J m _ _ a
    cases y
    · exact (le_max_left _ _).trans k
    · exact (le_max_right _ _).trans k

theorem eliminates :
    value (weight G f) (fun _ => M)=
      value (weight G (fun i x => f i (fun j => (x j : Short J).val))) (fun _ => restrict J M) := by
  symm
  apply Fintype.sum_of_injective (fun x p => (x p : Short J).val)
    (fun _ _ e => funext fun p => Subtype.ext (congrFun e p))
  · intro x n
    by_contra z
    exact n ⟨(fun p => ⟨x p,supported J G f h b m x z p⟩),rfl⟩
  intro x
  rfl

theorem no_short (t : ∀ x, J.w x≠0) : value (weight G f) (fun _ => M)=0 := by
  obtain ⟨p⟩ := occupied G b
  apply Finset.sum_eq_zero
  intro x _
  by_contra z
  exact t _ (supported J G f h b m x z p)

end Holant.Framework.Sliding
