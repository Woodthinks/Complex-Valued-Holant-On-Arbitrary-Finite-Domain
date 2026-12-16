import Holant.PlacementHard
import Holant.RankAdmitted
import Holant.SpecializationStrict

/-! The analogous reduction for a graph with a nontrivial kernel.
The equality projection is first supplied by a pair of rank grids. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Rank Oracle Channel Channel.Register
variable {C D X Y I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Nonempty D] [Fintype X] [DecidableEq X] [Fintype I]
variable {A : Bundle C} {S : Set (Gate A D)} {code answer : Y → Word}

theorem strict (P : Placement C D X) (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (h : Common S) {E : I → Op X} (r : Resolution E)
    (g : BlockGraph ((P.pair P).ordinary S) E) : Hard code answer := by
  have t := (P.pair P).source s one inh h
  obtain ⟨Q,W,U,hQ,w,j,a,b⟩ := Specialization.strict_endpoint t.field r g
  have p := P.double_supply (t.simultaneously j a b)
  exact sector_hard _ _ legal hQ w p
    ⟨1,Or.inr (Or.inr ((P.pair P).ordinary S).one_mem),expand_one _ _⟩
    ⟨_,Or.inl rfl,rfl⟩

theorem cover_strict {F : Alphabet D} (g : Gadget F) (P : Placement Bool D X)
    {T : Four D} (ht : T ∈ closure (Gauge.orbit g.eval)) (ha : ∀ i, IsAlgebraic ℚ (T i))
    {E : I → Op X} (r : Resolution E)
    (m : BlockGraph ((P.pair P).ordinary (start T)) E) : HardRestriction g :=
  P.strict (legal g) (supply_on_cover g ht).finite (start_one T)
    (fun _ => ⟨()⟩) (start_common ha) r m

end Holant.Cook.Directed.Placement
