import Holant.MachinePureColumns

/-!
# Residue tests at all live label tuples

Projection onto any of the individual line spaces can be evaluated by
columns. This allows residue extension fields in which the visible label
set has been renumbered, duplicated or padded with zero projections.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {R K L I : Type} [CommRing R] [Field K] [Field L]
  [Fintype I] [DecidableEq I] {D J B : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

theorem ProductTest.reduce (u : R →+* L) (hu : Function.Injective u)
    (ρ : R →+* K) (f g : (∀ i, D i) → R)
    (P : ∀ i, J i → Matrix (D i × D i) (D i × D i) R)
    (thin : ∀ i j, Thin ((P i j).map u))
    (idem : ∀ i j, (P i j).map u * (P i j).map u = (P i j).map u)
    (h : ProductTest (D := D) (fun i j => (P i j).map u) (u ∘ f) (u ∘ g)) :
    ProductTest (D := D) (fun i j => (P i j).map ρ) (ρ ∘ f) (ρ ∘ g) := by
  let A : ∀ i, (J i × (D i × D i)) → Matrix (D i) (D i) R :=
    fun i z => sample (P i z.1) z.2
  apply ProductTest.certify (A := fun i j => (A i j).map ρ)
  · intro i j M hm
    obtain ⟨a,c,e⟩ := (Thin.specialize u hu ρ (thin i j)).column hm
    exact ⟨(j,a),c,e⟩
  refine product_transfer u hu ρ f g A (fun j => ?_)
  exact h _ fun i => ⟨(j i).1,sampling (idem i _) (j i).2⟩

omit [∀ i, Nonempty (D i)] in
theorem ProductTest.relabel [∀ i, Nonempty (J i)]
    {P : ∀ i, J i → Matrix (D i × D i) (D i × D i) K}
    {Q : ∀ i, B i → Matrix (D i × D i) (D i × D i) K}
    {f g : (∀ i, D i) → K} (h : ProductTest P f g)
    (cover : ∀ i b, Q i b = 0 ∨ ∃ j, Q i b = P i j) : ProductTest Q f g := by
  intro M hm
  apply h
  intro i
  obtain ⟨b,hb⟩ := hm i
  rcases cover i b with n|⟨j,e⟩
  · rw [n,Matrix.zero_mulVec] at hb
    exact ⟨Classical.arbitrary _,by rw [← hb,Matrix.mulVec_zero]⟩
  exact ⟨j,e ▸ hb⟩

omit [DecidableEq I] in
theorem reduce_pair (u : R →+* L) (hu : Function.Injective u)
    (ρ : R →+* K) (f g : I → R) (h : (u ∘ g) ⬝ᵥ (u ∘ f) = 1) :
    (ρ ∘ g) ⬝ᵥ (ρ ∘ f) = 1 := by
  rw [← Follows.read] at h ⊢
  rw [hu (h.trans (map_one _).symm),map_one]

end Holant.Oracle.Chart.Weyl
