import Holant.MachinePurePauli

/-!
# Algebraic transport of a product-line test

The source and residue kets share an integral model, including
their duals. A nonzero residue expectation forces the characteristic
zero expectation to be nonzero. Thus the eigenvector equation can
be specialized without deciding a zero test in the source field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Follows
open Matrix
variable {R K L A : Type} [CommRing R] [Field K] [Field L] [Fintype A]

theorem read {S : Type} [CommRing S] (u : R →+* S) (a b : A → R) :
    u (a ⬝ᵥ b) = (u ∘ a) ⬝ᵥ (u ∘ b) := by
  simp [dotProduct]

theorem act {S : Type} [CommRing S] (u : R →+* S) (M : Matrix A A R) (a : A → R) :
    u ∘ (M *ᵥ a) = M.map u *ᵥ (u ∘ a) := by
  funext i
  simp [Matrix.mulVec,dotProduct]

theorem specialize (u : R →+* L) (hu : Function.Injective u) (ρ : R →+* K)
    (M : Matrix A A R) (f g : A → R)
    (h : Follows (u ∘ f) (u ∘ g) (M.map u)) :
    Follows (ρ ∘ f) (ρ ∘ g) (M.map ρ) := by
  unfold Follows at h ⊢
  rw [← act,← read] at h ⊢
  intro nz
  have ne : u (g ⬝ᵥ (M *ᵥ f)) ≠ 0 :=
    fun he => nz (by rw [hu (he.trans (map_zero u).symm),map_zero])
  funext i
  have v := congrFun (h ne) i
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,← map_mul] at v ⊢
  exact congrArg ρ (hu v)

end Holant.Quadratic.Follows
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {R K L I : Type} [CommRing R] [Field K] [Field L]
  [Fintype I] [DecidableEq I] {D J B : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]

omit [∀ i, DecidableEq (D i)] in
theorem ProductTest.certify {P : ∀ i, B i → Matrix (D i × D i) (D i × D i) K}
    {A : ∀ i, J i → Matrix (D i) (D i) K}
    (match_line : ∀ i u M, P i u *ᵥ flat M = flat M → ∃ j, ∃ a : K, M = a • A i j)
    {f g : (∀ i, D i) → K} (follow : ∀ j : ∀ i, J i,
      Follows f g (kron fun i => A i (j i))) : ProductTest P f g := by
  intro M hm
  choose b hb using hm
  choose j c hc using fun i => match_line i (b i) (M i) (hb i)
  have e : kron M = (∏ i, c i) • kron (fun i => A i (j i)) := by
    ext
    simp only [kron,Matrix.of_apply,hc,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
  rw [e]
  exact (follow j).scaled _

omit [∀ i, DecidableEq (D i)] in
theorem product_transfer (u : R →+* L) (hu : Function.Injective u)
    (ρ : R →+* K) (f g : (∀ i, D i) → R) (A : ∀ i, J i → Matrix (D i) (D i) R)
    (follow : ∀ j : ∀ i, J i, Follows (u ∘ f) (u ∘ g)
      (kron fun i => (A i (j i)).map u)) (j : ∀ i, J i) :
    Follows (ρ ∘ f) (ρ ∘ g) (kron fun i => (A i (j i)).map ρ) := by
  let W := Matrix.of fun x y : ∀ i, D i => ∏ i, A i (j i) (x i) (y i)
  have e {S : Type} [Field S] (z : R →+* S) :
      W.map z = kron fun i => (A i (j i)).map z := by
    ext
    simp [W,kron]
  rw [← e]
  exact Follows.specialize u hu ρ W f g (by rw [e]; exact follow j)

end Holant.Oracle.Chart.Weyl
