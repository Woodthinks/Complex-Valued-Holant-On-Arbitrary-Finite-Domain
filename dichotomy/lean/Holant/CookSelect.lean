import Holant.CookTests

/-!
# A selected sector as an independent two-wire problem

The same representation supplies the identity and the active gate in
all closed diagrams, including diagrams with disconnected components.
The reference cycle crosses every component and every fixed test.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle TwoWire.Fibre
open scoped Classical

variable {C D Y I : Type} [Fintype C] [DecidableEq C] [Fintype D] [Fintype Y] [Fintype I]
variable {B : I → Type} [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)] [∀ l, Nonempty (B l)]
variable {ε : Bool} {ok : Answer → Prop} {A : Bundle C} {S : Set (Gate A.double D)}

theorem FiniteSupply.synchronize (s : FiniteSupply ε ok S)
    (e : State A D ≃ Y) (i : ∀ l, Matrix Y (B l) ℂ) (j : ∀ l, Matrix (B l) Y ℂ)
    (ji : ∀ l, j l * i l = 1) (orth : ∀ l m, l ≠ m → j l * i m = 0)
    (V : ∀ l, TwoWire.Gate (B l)) (alg : ∀ l x y, IsAlgebraic ℚ (V l x y))
    (access : ∀ b : Bool, expand A e (∑ l,
      TwoWire.embed (i l) (j l) (TwoWire.withId (V l) b)) ∈ S) (l : I) :
    Supply ε ok (Set.range (fun b => TwoWire.paired (TwoWire.withId (V l) b))) := by
  obtain ⟨U,hU,w,k,hk,formula⟩ := distinguish V alg l
  let M := fun b => expand A e (combined V i j b)
  have sub : Set.range M ⊆ S := by rintro _ ⟨b,rfl⟩; exact access b
  obtain ⟨K,hK,aK,p⟩ := s _ (Set.finite_range M) sub
  refine ⟨K ∪ Set.range k,hK.union (Set.finite_range k),?_,?_⟩
  · rintro _ (hz|⟨u,rfl⟩)
    · exact aK _ hz
    · exact hk u
  intro R r
  have q : TwoWire.Solver ε ok R (combined V i j) :=
    to_wires A e (p R (fun z hz => r z (Or.inl hz)) M (fun b => ⟨b,rfl⟩))
  have t : TwoWire.Solver ε ok R (gate V) := directSolver V i j ji orth q
  have v : TwoWire.Solver ε ok R (TwoWire.withId (V l)) := by
    intro X enc G h
    let f := fun x u => k u * TwoWire.Fibre.weight V (TwoWire.tests (w u) (G x))
    have hf (u) : Exact ε ok enc R.basis R.map (fun x => f x u) :=
      (Exact.constant enc R.basis (r _ (Or.inr ⟨u,rfl⟩))).mul (weighted V (h.tests (w u)) t)
    exact (Exact.sum_fixed (u := f) hf).cong (fun x => (formula (G x)).symm)
  have z : Solver ε ok R (fun b => TwoWire.paired (TwoWire.withId (V l) b)) := v.paired
  exact z.pool

end Holant.Cook.Directed
