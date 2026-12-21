import Framework.PortLayouts

/-! Replace labels by their codes while leaving every ordered pin and every numerical entry fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open Structure

variable {I J V E D : Type} {r : I → ℕ} {l : V → I}
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

theorem relabel (w : Layout r l E) (f : (i : I) → Tensor D (r i))
    (u : J → I) (k : V → J) (h : u ∘ k=l) :
    ∃ y : Layout (r ∘ u) k E,
      (wiring y).eval (fun j => f (u j)) Empty.elim=(wiring w).eval f Empty.elim := by
  subst l
  exact ⟨w,rfl⟩

theorem encode (w : Layout r l E) (f : (i : I) → Tensor D (r i)) (e : I ≃ J) :
    ∃ G : Wiring (r ∘ e.symm) V E Empty,
      G.eval (fun j => f (e.symm j)) Empty.elim=(wiring w).eval f Empty.elim := by
  obtain ⟨y,t⟩ := relabel w f e.symm (e ∘ l) (by funext v; simp)
  exact ⟨wiring y,t⟩

def decode {J : Type} (r : I → ℕ) (u : J → I) (G : Wiring (r ∘ u) V E Empty) :
    Layout r (u ∘ G.label) E := Bond.ports G

theorem decoded (r : I → ℕ) (u : J → I) (G : Wiring (r ∘ u) V E Empty)
    (f : (i : I) → Tensor D (r i)) :
    G.eval (fun j => f (u j)) Empty.elim=(wiring (decode r u G)).eval f Empty.elim := by
  have a := congrArg
    (fun x : Wiring (r ∘ u) V E Empty => x.eval (fun j => f (u j)) Empty.elim) (layout G)
  exact a.symm

end Holant.Framework.Plans
