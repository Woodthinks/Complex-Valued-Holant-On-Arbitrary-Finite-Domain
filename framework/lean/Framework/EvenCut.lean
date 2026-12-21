import Framework.Nonbridge

/-! Every edge of a connected all-even input is a nonbridge. Parity counts incidences only. Evaluation itself remains complex. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
namespace Holant.Framework.DirectSum
open Bond Realification

variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E]

def bit (x : Bool) : ZMod 2 := if x then 1 else 0

omit [DecidableEq E] in
theorem parity (h : ∀ v, Even (r (G.label v))) (s : V → Bool) :
    (∑ e, (bit (s (owner G (e,true))) + bit (s (owner G (e,false)))))=0 := by
  have e : (∑ p : E × Bool, bit (s (owner G p)))=0 := by
    rw [← (ports G).sum_comp (fun p => bit (s (owner G p))),Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro v _
    have k : (r (G.label v) : ZMod 2)=0 := by
      obtain ⟨a,m⟩ := h v
      rw [m,Nat.cast_add]
      exact (show ∀ z : ZMod 2, z+z=0 by decide) _
    simp only [owner,Equiv.symm_apply_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,k,zero_mul]
  simpa only [Fintype.sum_prod_type,Fintype.sum_bool] using e

omit [DecidableEq E] in
theorem even (h : ∀ v, Even (r (G.label v))) (c : Connected G) (e : E) : Nonbridge G e := by
  intro s t
  apply c
  intro x
  by_cases a : x=e
  · subst x
    have k := parity G h s
    rw [Fintype.sum_eq_single e] at k
    · exact (show ∀ i j, bit i+bit j=0 → i=j by decide) _ _ k
    intro j b
    rw [t j b]
    exact (show ∀ z : ZMod 2, z+z=0 by decide) _
  exact t x a

end Holant.Framework.DirectSum
