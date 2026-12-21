import Framework.BalancedEncoding
import Framework.SubdivisionValue

/-! Forward direction of the odd encoding, including input loops and all identity components. The graph size has an explicit linear bound. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Plans SignLayer

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R] [DecidableEq Q]
variable (F : Alphabet D) (p : ℕ) (e : Index (Option D) R ≃ Q)

def price (p : ℕ) := 2+(2*p+1)*(5+2*p)

theorem linear (v m : ℕ) :
    cost p (v+m) (m*2) ≤ price p*(v+m) := by
  unfold cost price
  rw [add_mul 2 ((2*p+1)*(5+2*p)),mul_assoc (2*p+1),add_mul 5]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))

theorem forward (a : 0<p) (G : Instance F) :
    ∃ (H : Instance (target F p e)) (c : ℕ), H.size ≤ price p*G.size ∧ c ≤ H.size ∧
      Holant.partition G=Holant.partition H/(2:ℂ)^c := by
  let w : Layout F.degree G.graph.label (Fin G.edges) := Bond.ports G.graph
  obtain ⟨H,c,h,k,u⟩ := balanced_encoding F p e a (divide F w) (bipartite F w)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  refine ⟨H,c,h.trans (linear p _ _),k,?_⟩
  have t : wiring w=G.graph := layout G.graph
  rw [u,divided,t,mul_div_cancel_left₀ _ (pow_ne_zero c (by norm_num : (2:ℂ)≠0))]
  rfl

end Holant.Framework.OddLift
