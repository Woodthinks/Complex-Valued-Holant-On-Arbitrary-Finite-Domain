import Framework.ChargeBalance
import Framework.LoadVanishing

/-! Connectivity propagates the core label from a branch to every vertex and every edge. For a nonzero summand the local hypotheses follow from the reached space. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
noncomputable section
namespace Holant.Framework.Reached
open Bond Realification Sliding
variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) (c : E → Choice)
variable [Fintype V] [Fintype E]

theorem forced (k : Branch G) (h : ∀ v, Viable (palette G c v)) : c=fun _ => .inl true := by
  classical
  let q (v : V) := ∀ i, palette G c v i=.main
  have x (p : E × Bool) : q (owner G p) ↔ c p.1=.inl true := by
    rw [← both _ p.2]
    change q (owner G p) ↔ tags c p=.main
    rw [← at_end G c p]
    exact ⟨fun t => t _,fun t => uniform G c h _ (.inr ⟨_,t⟩)⟩
  obtain ⟨_,⟨v,b⟩,t⟩ := k
  have u : q v := uniform G c h v (.inl b)
  have stable (e : E) : q (owner G (e,true)) ↔ q (owner G (e,false)) :=
    (x (e,true)).trans (x (e,false)).symm
  obtain ⟨a,m⟩ := t (fun i => decide (q i)) (fun e => by simp only [stable e])
  have y : true=a := by simpa only [decide_eq_true u] using m v
  funext e
  exact (x (e,true)).mp (of_decide_eq_true ((m _).trans y.symm))

end Holant.Framework.Reached
