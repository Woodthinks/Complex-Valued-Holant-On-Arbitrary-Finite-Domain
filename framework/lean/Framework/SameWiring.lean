import Framework.CombineLayouts

/-! Evaluation depends on the pairing, independently of the names of the edges and of the order of their two ends. Auxiliary edges thus disappear with no scalar factor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans
open Structure

variable {I V E J D : Type} {r t : I → ℕ} {l : V → I}
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [Fintype D]
variable (p : Layout r l E) (f : (i : I) → Tensor D (r i))

theorem same (w : Layout r l J) (e : E ≃ J) (h : ∀ i, (w i).1=e (p i).1) :
    (wiring p).eval f Empty.elim=(wiring w).eval f Empty.elim := by
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl D))
  intro z
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (f (l v))
  funext i
  erw [at_port,at_port,h]
  simp

theorem combined (q : Layout t l J) :
    (wiring (combine p q)).eval (weights f t) Empty.elim=(wiring p).eval f Empty.elim := by
  rw [erased _ f (clean p q)]
  exact (same p f _ retain (retained p q)).symm

end Holant.Framework.Plans
