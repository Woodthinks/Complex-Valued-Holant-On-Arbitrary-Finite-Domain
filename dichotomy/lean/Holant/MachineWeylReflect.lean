import Holant.MachinePureTransfer

/-!
# Restricting the eigenline calculation to the working field
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {K L I : Type} [Field K] [Field L]
  [Fintype I] [DecidableEq I] {D J : I → Type}
  [∀ i, Fintype (D i)]
  {Q : ∀ i, J i → Matrix (D i × D i) (D i × D i) K}
  {f g : (∀ i, D i) → K}

theorem ProductTest.reflect (θ : K →+* L)
    (h : ProductTest (D := D) (fun i j => (Q i j).map θ) (θ ∘ f) (θ ∘ g)) :
    ProductTest Q f g := by
  intro M hm
  have v := h (fun i => (M i).map θ) (by
    intro i
    obtain ⟨t,ht⟩ := hm i
    refine ⟨t,?_⟩
    change (Q i t).map θ *ᵥ (θ ∘ flat (M i)) = θ ∘ flat (M i)
    rw [← Follows.act,ht])
  have z : (kron M).map θ = kron fun i => (M i).map θ := by
    ext
    simp [kron]
  rw [← z] at v
  exact Follows.specialize θ θ.injective (RingHom.id K) _ _ _ v

theorem norm_reflect (θ : K →+* L) (h : (θ ∘ g) ⬝ᵥ (θ ∘ f) = 1) :
    g ⬝ᵥ f = 1 :=
  θ.injective (by rw [Follows.read,map_one,h])

end Holant.Oracle.Chart.Weyl
