import Framework.LayoutLabels

/-! Changing the list of label names preserves a closed contraction whenever the prescribed arities and entries are respected, including at implicit equalities. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open Structure

variable {D I J V E : Type} {r : I → ℕ} {s : J → ℕ} [Fintype D]
variable [Fintype V] [Fintype E] [DecidableEq E]
variable (u : J → I) (f : (i : I) → Tensor D (r i)) (g : (j : J) → Tensor D (s j))
variable (a : ∀ j, s j=r (u j)) (b : ∀ j x, g j x=f (u j) (x ∘ (finCongr (a j)).symm))
include a b

theorem raise (G : Wiring s V E Empty) :
    ∃ H : Wiring r V E Empty, G.eval g Empty.elim=H.eval f Empty.elim := by
  have t : s=r ∘ u := funext a
  subst s
  have k : g=fun j => f (u j) := funext fun j => funext fun x => b j x
  exact ⟨wiring (decode r u G),by rw [k]; exact decoded _ _ _ _⟩

theorem restrict (G : Wiring r V E Empty) (h : ∀ v, G.label v ∈ Set.range u) :
    ∃ H : Wiring s V E Empty, G.eval f Empty.elim=H.eval g Empty.elim := by
  have t : s=r ∘ u := funext a
  subst s
  have k : g=fun j => f (u j) := funext fun j => funext fun x => b j x
  choose l hl using h
  let p : Layout r G.label E := Bond.ports G
  obtain ⟨y,q⟩ := relabel p f u l (funext hl)
  refine ⟨wiring y,?_⟩
  have i : wiring p=G := layout G
  rw [k,q,i]

end Holant.Framework.Plans
