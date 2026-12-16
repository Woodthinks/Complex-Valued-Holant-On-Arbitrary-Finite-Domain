import Holant.PlacementTurn
import Holant.CookSector

/-! A nonproduct Gram obstruction in the cone implies bit-model
hardness. The two possible interactions use the original boundary or
an ordered pair of copies of that same boundary. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Oracle Channel Channel.Mixing Channel.Register Matrix
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Nonempty D] [Fintype X] [DecidableEq X]
variable {A : Bundle C} {S : Set (Gate A D)} {code answer : Y → Word}

theorem graph (P : Placement C D X) (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (h : Common S) (g : GraphIn {M | (P.pair P).Allows S M}) : Hard code answer := by
  have t := (P.pair P).source s one inh h
  obtain ⟨K,hK,hR⟩ := t.field
  apply graph_hard P.ports P.coordinates K legal ((P.pair P).ordinary S).one_mem
    (over hR) (P.double_supply t.eval)
  obtain ⟨I,hI,F,b,u,m⟩ := g
  exact ⟨I,hI,F,b,u,(P.pair P).to_seen S ((P.pair P).closed S m)⟩

theorem gram (P : Placement C D X) (legal : ∃ a, Matches code answer a)
    (s : FiniteSupply true (Matches code answer) S) (one : 1 ∈ S) (inh : ∀ c, Nonempty (A.port c))
    (h : Common S) (ha : ∀ T ∈ S, OpenCone S A Tᴴ)
    {M : Op (X × X)} (hg : GramObstruction M) (hm : (P.pair P).Allows S M) :
    Hard code answer := by
  let p : ∀ _ : Unit, Placement C D X := fun _ => P
  let R := returns (β := fun _ : Unit => X) p one inh ha
  rcases gram_graph (R := R) (τX := .atom ()) hg hm with g|g
  · exact P.graph legal s one inh h g
  · exact (P.pair P).graph legal s one inh h g

omit [Fintype C] [DecidableEq C] in
theorem cover_gram {F : Alphabet D} (g : Gadget F) (P : Placement Bool D X)
    {T : Four D} (ht : T ∈ closure (Gauge.orbit g.eval)) (hb : Holant.Directed.Balanced T)
    (ha : ∀ i, IsAlgebraic ℚ (T i)) {M : Op (X × X)}
    (hg : GramObstruction M) (hm : (P.pair P).Allows (start T) M) : HardRestriction g :=
  P.gram (legal g) (supply_on_cover g ht).finite (start_one T) (fun _ => ⟨()⟩)
    (start_common ha) (balanced_start hb) hg hm

end Holant.Cook.Directed.Placement
