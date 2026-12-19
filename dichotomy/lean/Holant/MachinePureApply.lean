import Holant.MachinePureGauge
import Holant.MachineWeylPresentation

/-!
# Specialization from isometric charts to residue charts

Only the two states and the line projections in the chosen bases
must descend through the common ring. The bases, their normalizing
scalars, and the projective group representatives are auxiliary
objects over the complex numbers.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Weyl

variable {I R K : Type} [Fintype I] [DecidableEq I] [CommRing R] [Field K]
  {D G L : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] [∀ i, Nonempty (D i)]
  [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (T : ∀ i, Projective (D i) (G i))
  {U V : ∀ i, Op (D i)}
  {x y : (∀ i, D i) → ℂ}

theorem reduced_test (u : R →+* ℂ) (hu : Function.Injective u)
    (ρ : R →+* K) (f g : (∀ i, D i) → R)
    (P : ∀ i, G i → Matrix (D i × D i) (D i × D i) R)
    {Q : ∀ i, L i → Matrix (D i × D i) (D i × D i) K}
    (hg : ProductTest (D := D) (fun i => (T i).lineProjector) x y) (hn : y ⬝ᵥ x = 1)
    (uv : ∀ i, U i * V i = 1) (vu : ∀ i, V i * U i = 1)
    {a b : ℂ} (e : b * a = 1)
    (hf : u ∘ f = a • (Oracle.Chart.Weyl.kron U *ᵥ x))
    (hd : u ∘ g = b • (y ᵥ* Oracle.Chart.Weyl.kron V))
    (hp : ∀ i j, (P i j).map u = moved U V (fun i => (T i).lineProjector) i j)
    (cover : ∀ i k, Q i k = 0 ∨ ∃ j, Q i k = (P i j).map ρ) :
    ProductTest Q (ρ ∘ f) (ρ ∘ g) ∧ (ρ ∘ g) ⬝ᵥ (ρ ∘ f) = 1 := by
  classical
  constructor
  · refine ProductTest.relabel (ProductTest.reduce u hu ρ f g P ?_ ?_ ?_) cover
    · intro i j
      rw [hp]
      exact ((T i).moved_pair j (uv i) (vu i)).thin
    · intro i j
      rw [hp]
      unfold moved
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc _ (Stack.action (V i) _) (Stack.action (U i) _),
        Stack.inv (vu i),Matrix.mul_one,Matrix.mul_assoc _ ((T i).lineProjector j) ((T i).lineProjector j),
        (T i).line_resolution.idem j]
    · simp only [hp,hf,hd]
      exact (hg.gauge uv vu).scale e
  · apply reduce_pair u hu ρ f g
    rw [hf,hd]
    exact norm_gauge hn e vu

end Holant.Pauli.Projective
