import Holant.ClassicalCombinedCatalog
import Holant.ClassicalPanel

/-! The numerical sector names may be different from the original
physical labels. Relabeling the code preserves both available tables and
their exact residue values. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Interpolation

theorem cone_precompose {I J : Type} (e : J → I) {S : Set (I → ℂ)} {T : Set (J → ℂ)}
    (hST : ∀ f ∈ S, f ∘ e ∈ T) {f : I → ℂ} (hf : f ∈ cone S) : f ∘ e ∈ cone T := by
  intro q hq
  rw [← MvPolynomial.eval_rename]
  apply hf
  rintro _ ⟨z,f₀,hf₀,rfl⟩
  rw [MvPolynomial.eval_rename]
  exact hq _ ⟨z,f₀ ∘ e,hST f₀ hf₀,rfl⟩

end Holant.Interpolation

namespace Holant.Pauli.Display
open Matrix Cook.Directed Channel ClassicalSum
open scoped Classical Kronecker

variable {C D X I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype X] [Fintype I] [Fintype J]
  {P : Placement C D X} {E : I → Op X}

theorem Code.rename (h : Code S P E) (e : J ≃ I) : Code S P (E ∘ e) := by
  refine ⟨h.sectors.rename e,?_⟩
  have he : Register.control (E ∘ e) (E ∘ e) = Register.control E E :=
    e.sum_comp (fun i => E i ⊗ₖ E i)
  rw [he]
  exact h.copy

namespace Catalog

attribute [local instance] tupleSort Catalog.occupiedTuple

variable {σ τ : Type} {D₀ : σ → Type} {D₁ : τ → Type}
  [∀ u,Fintype (D₀ u)] [∀ u,Fintype (D₁ u)] (W : Catalog S D₀)
  (s : τ → σ) (e : ∀ u,D₁ u ≃ D₀ (s u))

def relabel : Catalog S D₁ where
  A := W.A ∘ s
  finite := fun u => W.finite (s u)
  decide := fun u => W.decide (s u)
  occupied := fun u => W.occupied (s u)
  P u := W.P (s u)
  E u := W.E (s u) ∘ e u
  code u := (W.code (s u)).rename (e u)

abbrev tupleRelabel (u : I → τ) : Tuple D₁ u ≃ Tuple D₀ (s ∘ u) :=
  Equiv.piCongrRight (fun i => e (u i))

omit [Fintype I] in
theorem relabel_has {u : I → τ} {f : Tuple D₀ (s ∘ u) → ℂ} (h : W.Has (s ∘ u) f) :
    (W.relabel s e).Has u (f ∘ tupleRelabel s e u) := by
  intro _ _
  have he : diag ((W.relabel s e).sectors u) (f ∘ tupleRelabel s e u) = diag (W.sectors (s ∘ u)) f :=
    (tupleRelabel s e u).sum_comp (fun x => f x • W.sectors (s ∘ u) x)
  exact Eq.mpr (congrArg ((W.place (s ∘ u)).Allows S) he) h

variable [DecidableEq D] [Nonempty D] (H : Physical S)

omit [Fintype I] in
theorem relabel_family {u : I → τ} {f : Tuple D₀ (s ∘ u) → ℂ} (h : (W.family H).has (s ∘ u) f) :
    ((W.relabel s e).family H).has u (f ∘ tupleRelabel s e u) := by
  apply Interpolation.cone_precompose (tupleRelabel s e u) _ h
  exact fun _ hn => W.relabel_has s e hn

omit [Fintype I] in
theorem relabel_residue {A K : Type} [CommRing A] [Field K] (φ : A →+* ℂ) (ρ : A →+* K)
    {u : I → τ} {f : Tuple D₀ (s ∘ u) → K} (h : (W.family H).residue φ ρ (s ∘ u) f) :
    ((W.relabel s e).family H).residue φ ρ u (f ∘ tupleRelabel s e u) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g ∘ tupleRelabel s e u,?_ ,?_⟩
  · change ((W.relabel s e).family H).has u ((φ ∘ g) ∘ tupleRelabel s e u)
    exact W.relabel_family s e H hg
  · exact congrArg (fun t => t ∘ tupleRelabel s e u) he

end Catalog
end Holant.Pauli.Display
