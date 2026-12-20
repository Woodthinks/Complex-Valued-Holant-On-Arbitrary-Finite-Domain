import Holant.ResidueRegisteredMask

/-! Product ranges implement union of two sets of complete sector
measurements. This gives finite accumulation without addition of gates. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} (W : N.Profile p) (i : W.L.I)

variable [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] (H : Physical S)
  {f g : W.J → Prop}

include H in
theorem mask_corner (m : ∀ j,f j → W.Marked j i) (j : W.J) (T : W.Packet j i) :
    W.mask i f m j = cornerState (packetLine (W.L.position i j) T.T)
        (Fintype.card (Fin T.n) : ℂ)⁻¹ (decide (f j)) := by
  by_cases hf : f j
  · rw [W.mask_true i H m hf T,decide_eq_true hf]
    rfl
  rw [W.mask_false i m hf,decide_eq_false hf,packet_center_scalar _ _ (W.L.position_iso i j)]
  simp [scalarSlotCenter,pow_two]

include H in
theorem mask_union (u : ∀ j,f j → W.Marked j i) (v : ∀ j,g j → W.Marked j i)
    (w : ∀ j,f j ∨ g j → W.Marked j i) (j : W.J) :
    productRange (W.mask i f u j) (W.mask i g v j) =
      W.mask i (fun j => f j ∨ g j) w j := by
  by_cases yes : f j ∨ g j
  · let T := W.recover j i (w j yes)
    rw [W.mask_corner i H u j T,W.mask_corner i H v j T,
      W.mask_corner i H (f := fun j => f j ∨ g j) w j T,
      packet_center_product _ _ (W.L.position_iso i j)]
    by_cases lf : f j <;> by_cases lg : g j <;> simp [lf,lg] at *
  rw [W.mask_false i u (fun h => yes (.inl h)),W.mask_false i v (fun h => yes (.inr h)),
    W.mask_false i (f := fun j => f j ∨ g j) w yes]
  exact scalarSlotCenter_product _ (W.L.position_iso i j)

include H in
theorem realize_union (a : W.Realizes i f) (b : W.Realizes i g) :
    W.Realizes i (fun j => f j ∨ g j) := by
  obtain ⟨u,hf⟩ := a
  obtain ⟨v,hg⟩ := b
  let w : ∀ j,f j ∨ g j → W.Marked j i := fun j e => e.elim (u j) (v j)
  refine ⟨w,?_⟩
  by_cases occupied : Nonempty W.J
  · let h := W.blockHistory (Classical.choice occupied)
    have joint := controls_productRange H h (Physical.matrices (N.position p))
      (W.mask i f u) (W.mask i g v) hf hg
    rw [← funext (W.mask_union i H u v w)]
    exact joint
  have eq : W.mask i (fun j => f j ∨ g j) w = W.mask i f u :=
    funext fun j => (occupied ⟨j⟩).elim
  rw [eq]
  exact hf

end Holant.Pauli.Sites.Profile
