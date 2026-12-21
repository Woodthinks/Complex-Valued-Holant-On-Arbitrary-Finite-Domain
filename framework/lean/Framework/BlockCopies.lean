import Holant.Network

/-! Replacing a vertex by a block of identical ordered vertices preserves every summand. No field operation is used on the states. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Powers


variable {I V E B D : Type} (m : I → ℕ) {r : I → ℕ}

def arities (m r : I → ℕ) := fun i => m i*r i

def weight (f : (i : I) → (Fin (r i) → D) → ℂ) (i : I)
    (x : Fin (arities m r i) → D) : ℂ :=
  ∏ k : Fin (m i), f i (fun j => x (finProdFinEquiv (k,j)))

abbrev Copies (l : V → I) := (Σ v, Fin (m (l v)))

def ordering (r : I → ℕ) (l : V → I) :
    (Σ w : Copies m l, Fin (r (l w.1))) ≃ (Σ v, Fin (arities m r (l v))) :=
  (Equiv.sigmaAssoc (fun v (_ : Fin (m (l v))) => Fin (r (l v)))).trans
    (Equiv.sigmaCongrRight fun _ => (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv)

def split (G : Wiring (arities m r) V E B) : Wiring r (Copies m G.label) E B where
  label w := G.label w.1
  pin := (ordering m r G.label).trans G.pin

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
variable (f : (i : I) → (Fin (r i) → D) → ℂ)

omit [Fintype D] [Fintype E] [DecidableEq E] in
theorem summand (G : Wiring (arities m r) V E B) (u : E → D) (x : B → D) :
    (split m G).term f u x=G.term (weight m f) u x := by
  unfold Wiring.term
  rw [Fintype.prod_sigma]
  rfl

theorem split_eval (G : Wiring (arities m r) V E B) (x : B → D) :
    (split m G).eval f x=G.eval (weight m f) x :=
  Finset.sum_congr rfl fun u _ => summand m f G u x

end Holant.Framework.Powers
