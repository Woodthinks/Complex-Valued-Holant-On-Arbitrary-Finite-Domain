import Holant.CookEmbed
import Holant.CookSector

/-!
# Hardness on compressed bundles

An arbitrary coordinate injection and retraction are permitted. They
occur only in the fixed gate tables. The query uses the represented
identity on the subspace, of any positive rank, on idle wires.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Channel Channel.Mixing
open scoped Kronecker

variable {C D X Y Z I L : Type} [Fintype C] [DecidableEq C] [Fintype D]
variable [Fintype X] [DecidableEq X] [Fintype Y] [Fintype I]
variable {ε : Bool} {ok : Answer → Prop} {encode answer : Z → Word}
variable {A : Bundle C} {V : Set (Gate A.double D)}

theorem FiniteSupply.retract [Fintype L] (s : FiniteSupply ε ok V)
    (e : State A D ≃ Y) (i : Matrix Y X ℂ) (j : Matrix X Y ℂ)
    (ji : j*i = 1) (T : L → TwoWire.Gate X)
    (gate : ∀ l, expand A e (TwoWire.embed i j (T l)) ∈ V) :
    ∃ K : Set ℂ, K.Finite ∧ (∀ z ∈ K, IsAlgebraic ℚ z) ∧
      ∀ R : Presentation ℂ, (∀ z ∈ K, Fractional R.map z) → TwoWire.Solver ε ok R T := by
  let t := fun l => expand A e (TwoWire.embed i j (T l))
  have sub : Set.range t ⊆ V := by rintro _ ⟨l,rfl⟩; exact gate l
  obtain ⟨K,hK,aK,p⟩ := s _ (Set.finite_range t) sub
  refine ⟨K,hK,aK,?_⟩
  intro R r
  have h : TwoWire.Solver ε ok R (fun l => TwoWire.embed i j (T l)) :=
    to_wires A e (p R r t (fun l => ⟨l,rfl⟩))
  intro Q enc G g
  exact h.retract ji G g

theorem compressed_hard (A : Bundle C) (e : State A D ≃ Y)
    (i : Matrix Y X ℂ) (j : Matrix X Y ℂ) (ji : j*i = 1)
    {V : Set (Gate A.double D)} {P : I → Op X} {W : Matrix I I ℝ}
    (legal : ∃ a, Matches encode answer a)
    (h : Sector.Family P W) (w : ∀ a b, IsAlgebraic ℚ (W a b : ℂ))
    (s : FiniteSupply true (Matches encode answer) V)
    (one : expand A e ((i * j) ⊗ₖ (i * j)) ∈ V)
    (gate : expand A e ((i ⊗ₖ i) * graphArray P W * (j ⊗ₖ j)) ∈ V) :
    Hard encode answer := by
  have supply (b : Bool) :
      expand A e (TwoWire.embed i j (TwoWire.withId (graphArray P W) b)) ∈ V := by
    cases b
    · simpa only [TwoWire.embed,TwoWire.withId,Bool.false_eq_true,ite_false,Matrix.mul_one,
        Matrix.mul_kronecker_mul] using one
    · exact gate
  obtain ⟨K,hK,aK,p⟩ := s.retract e i j ji (TwoWire.withId (graphArray P W)) supply
  let u := fun t : I × I => (W t.1 t.2 : ℂ)
  have a : ∀ z ∈ K ∪ Set.range u, IsAlgebraic ℚ z := by
    rintro _ (hz|⟨q,rfl⟩)
    · exact aK _ hz
    · exact w _ _
  obtain ⟨R,r⟩ := Presentation.of_finite _ (hK.union (Set.finite_range u)) a
  refine TwoWire.hard_of_sector (R := R) legal h (fun a b => r _ (Or.inr ⟨(a,b),rfl⟩)) ?_
  intro Q enc G g
  exact p R (fun z hz => r z (Or.inl hz)) G g

end Holant.Cook.Directed
