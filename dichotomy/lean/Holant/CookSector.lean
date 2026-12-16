import Holant.CookEndpoint

/-! Hardness of a supplied sector interaction. The off-diagonal
entries may vanish. No assumption on the ranks of the projectors is
needed beyond their being nonzero. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Channel Channel.Mixing

variable {C D X Y I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype X] [DecidableEq X] [Fintype I]
variable {encode answer : Y → Word}

theorem sector_hard (A : Bundle C) (f : State A D ≃ X)
    {V : Set (Gate A.double D)} {P : I → Op X} {W : Matrix I I ℝ}
    (legal : ∃ a, Matches encode answer a)
    (h : Sector.Family P W) (w : ∀ i j, IsAlgebraic ℚ (W i j : ℂ))
    (s : FiniteSupply true (Matches encode answer) V)
    (one : 1 ∈ V) (gate : expand A f (graphArray P W) ∈ V) :
    Hard encode answer := by
  let t := fun i => expand A f (TwoWire.withId (graphArray P W) i)
  have sub : Set.range t ⊆ V := by
    rintro _ ⟨_|_,rfl⟩
    · change expand A f 1 ∈ V
      rw [expand_one]
      exact one
    · exact gate
  obtain ⟨K,hK,aK,p⟩ := s _ (Set.finite_range t) sub
  let u := fun i : I × I => (W i.1 i.2 : ℂ)
  have a : ∀ z ∈ K ∪ Set.range u, IsAlgebraic ℚ z := by
    rintro _ (hz|⟨i,rfl⟩)
    · exact aK _ hz
    · exact w _ _
  obtain ⟨R,r⟩ := Presentation.of_finite _ (hK.union (Set.finite_range u)) a
  have v := p R (fun z hz => r z (Or.inl hz))
  apply TwoWire.hard_of_sector (R := R) legal h (fun i j => r _ (Or.inr ⟨(i,j),rfl⟩))
  exact to_wires A f (v t (fun i => ⟨i,rfl⟩))

end Holant.Cook.Directed
