import Framework.BridgePairing

/-! Returning from a bundle. The same graph over the projected bridge labels gives the original scalar times one known nonzero factor for each edge. Extra labels in the new language are permitted. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Spaces Systems Observed

variable {D B I V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

variable {F : Alphabet D} (J : Diagram F (Unit ⊕ B)) {P : Op D B}
variable {L : Type} [Fintype L] (U : Matrix (B → D) L ℂ)
variable {c : ℂ}

theorem return_value (p : U*Uᵀ=P) (a : unbend P ∈ on F _)
    (t : Seen F (toTable (bridge J * P * (bridge J)ᵀ)) (c • toTable 1))
    (G : Wiring F.arity V E Empty) :
    G.eval (change (labels (attach J)) U) Empty.elim=c^Fintype.card E * G.eval F.entry Empty.elim := by
  rw [attach_change,twice]
  have e : (bridge J * U) * (bridge J * U)ᵀ=bridge J * P * (bridge J)ᵀ := by
    rw [Matrix.transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (bridge J) U,p]
  exact Bond.observable G _ (by rw [e];exact bridge_pair J a) (by rw [e];exact t)

theorem backward (p : U*Uᵀ=P) (a : unbend P ∈ on F _) (hc : c≠0)
    (t : Seen F (toTable (bridge J * P * (bridge J)ᵀ)) (c • toTable 1))
    {s : I → ℕ} (K : (i : I) → Diagram F (Fin (s i) × B))
    (u : Fin F.count → I) (ar : ∀ i, F.arity i=s (u i))
    (eq : ∀ i x, change (labels (attach J)) U i x=
      change (labels K) U (u i) (x ∘ (finCongr (ar i)).symm))
    (G : Wiring F.arity V E Empty) :
    ∃ W : Wiring s V E Empty, G.eval F.entry Empty.elim=
      (c^Fintype.card E)⁻¹ * W.eval (change (labels K) U) Empty.elim := by
  obtain ⟨W,w⟩ := Plans.raise u _ _ ar eq G
  exact ⟨W,by rw [← w,return_value J U p a t,inv_mul_cancel_left₀ (pow_ne_zero _ hc)]⟩

end Holant.Framework.BundledEdges
