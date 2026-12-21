import Framework.LoadCounting

/-! At a branch the common vertex load is zero. Connectivity forces every incident chain throughout the graph to have length one. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace Holant.Framework.Sliding
open Bond Realification
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) [Fintype V] [Fintype E]
variable (a : E × Bool → ℕ)

def Branch :=
  (∀ v, 2 ≤ r (G.label v)) ∧ (∃ v, 3 ≤ r (G.label v)) ∧ Connected G

theorem vanish (w : E × Bool → ℕ) (b : Branch G)
    (h : ∀ p, around G a p ≤ w p) (k : ∀ p, w p ≤ both a p) :
    ∀ p, w p=0 := by
  obtain ⟨d,⟨v,t⟩,c⟩ := b
  obtain ⟨l,q⟩ := tight G a d (fun p => (h p).trans (k p))
  have z : load G a v=0 := by
    by_contra n
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero n) (q v)
    omega
  have adj (e : E) : load G a (owner G (e,true))=load G a (owner G (e,false)) :=
    (l (e,true)).trans (l (e,false)).symm
  obtain ⟨x,y⟩ := c (fun i => decide (load G a i=0)) (fun e => by rw [adj e])
  have f : true=x := by simpa [z] using y v
  intro p
  have r : around G a p=0 := of_decide_eq_true ((y (owner G p)).trans f.symm)
  exact Nat.eq_zero_of_le_zero ((k p).trans (le_of_eq ((l p).symm.trans r)))

omit [Fintype E] [Fintype V] in
theorem occupied (b : Branch G) : Nonempty (E × Bool) := by
  obtain ⟨_,⟨v,t⟩,_⟩ := b
  exact ⟨ports G ⟨v,⟨0,by omega⟩⟩⟩

end Holant.Framework.Sliding
