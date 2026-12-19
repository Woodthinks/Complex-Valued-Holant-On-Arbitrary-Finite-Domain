import Holant.ZariskiPath
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! Generic points over countable coefficient fields in the ordinary
closure of a regular image. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set

variable {I J K A : Type}

/-- A point has exactly the polynomial relations over the chosen
coefficient ring that hold on the entire family. -/
def GenericOver [CommRing K] (φ : K →+* ℂ) (S : Set (J → ℂ)) (y : J → ℂ) : Prop :=
  ∀ p : MvPolynomial J K,
    MvPolynomial.eval₂ φ y p = 0 ↔ ∀ z ∈ S, MvPolynomial.eval₂ φ z p = 0

/-- In a Baire parameter space, open dense nonvanishing sets for the
countably many nontrivial polynomial tests give dense generic parameters. -/
theorem dense_generic_of_tests [TopologicalSpace A] [BaireSpace A] [Countable J]
    [CommRing K] [Countable K] (φ : K →+* ℂ) (f : A → J → ℂ)
    (hopen : ∀ P : MvPolynomial J K, IsOpen {x | MvPolynomial.eval₂ φ (f x) P ≠ 0})
    (hdense : ∀ P : MvPolynomial J K, (∃ x, MvPolynomial.eval₂ φ (f x) P ≠ 0) →
      Dense {x | MvPolynomial.eval₂ φ (f x) P ≠ 0}) :
    Dense {x | GenericOver φ (range f) (f x)} := by
  let p (P : MvPolynomial J K) (x : A) := MvPolynomial.eval₂ φ (f x) P
  let test := {P : MvPolynomial J K // ∃ x, p P x ≠ 0}
  let : Countable (MvPolynomial J K) :=
    Countable.of_equiv _ AddMonoidAlgebra.coeffEquiv.symm
  let U : test → Set A := fun Q => {x | p Q.val x ≠ 0}
  have ho (Q : test) : IsOpen (U Q) := hopen Q.val
  have hd (Q : test) : Dense (U Q) := hdense Q.val Q.property
  apply (dense_iInter_of_isOpen ho hd).mono
  intro x hx P
  constructor
  · intro hx0 z hz
    obtain ⟨y, rfl⟩ := hz
    by_contra hbad
    exact (mem_iInter.mp hx ⟨P, ⟨y, hbad⟩⟩) hx0
  · intro hall
    exact hall _ (mem_range_self x)

/-- In a polynomial parametrization, the parameters yielding generic
points over any countable coefficient ring are dense. -/
theorem dense_generic_preimage [Fintype I] [Countable J] [CommRing K] [Countable K]
    (φ : K →+* ℂ) {f : (I → ℂ) → J → ℂ} (hf : ∀ j, Regular (fun x => f x j)) :
    Dense {x | GenericOver φ (range f) (f x)} := by
  have hp (P : MvPolynomial J K) : Regular (fun x => MvPolynomial.eval₂ φ (f x) P) := by
    simpa only [MvPolynomial.eval₂_eq_eval_map] using Regular.eval hf (MvPolynomial.map φ P)
  apply dense_generic_of_tests φ f
    (fun P => isOpen_ne_fun (hp P).continuous continuous_const)
    (fun P => (hp P).dense_nonzero)

theorem closure_generic_of_dense [TopologicalSpace A] [CommRing K] (φ : K →+* ℂ)
    {f : A → J → ℂ} (hf : Continuous f) (hd : Dense {x | GenericOver φ (range f) (f x)}) :
    closure {y | y ∈ range f ∧ GenericOver φ (range f) y} = closure (range f) := by
  apply (closure_mono fun _ hy => hy.1).antisymm
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x, rfl⟩
  apply closure_mono _ (mem_closure_image hf.continuousAt (hd x))
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨mem_range_self _, hy⟩

theorem closure_generic_polynomial_image [Fintype I] [Countable J] [CommRing K] [Countable K]
    (φ : K →+* ℂ) {f : (I → ℂ) → J → ℂ} (hf : ∀ j, Regular (fun x => f x j)) :
    closure {y | y ∈ range f ∧ GenericOver φ (range f) y} = closure (range f) :=
  closure_generic_of_dense φ (continuous_pi fun i => (hf i).continuous) (dense_generic_preimage φ hf)

end Holant.Interpolation
