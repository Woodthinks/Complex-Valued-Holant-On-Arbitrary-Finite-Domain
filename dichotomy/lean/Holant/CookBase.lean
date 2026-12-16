import Holant.CookTerminal
import Holant.CookPool
import Holant.MachineBypass
import Holant.MachineCoordinates
import Holant.CoverQuery

/-!
# Computing typed diagrams from physical cover queries

Each query removes all identity vertices. The multiplication by the
number of assignments on the free circles, and the decoding of the
algebraic cover value, both run on the same stack machine.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Oracle Orbit

variable {X D : Type} {G : X → Net base Bool} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word}

theorem Available.removed (h : Available ε ok enc G) :
    CoverFamily ε ok enc (fun x => (G x).removed) :=
  ⟨size_program (p := fun x => (G x).label) h.order h.tag,
    compress_program (fun x => (G x).label) (fun x => (G x).edge false)
      h.order h.tag (h.next false ()),
    compress_program (fun x => (G x).label) (fun x => (G x).edge true)
      h.order h.tag (h.next true ())⟩

theorem Available.circles (h : Available ε ok enc G) :
    Unary ε ok enc (fun x => (G x).circles) :=
  (free_program (fun x => (G x).label) (fun x => (G x).edge false)
    h.order h.tag (h.next false ())).add
  (free_program (fun x => (G x).label) (fun x => (G x).edge true)
    h.order h.tag (h.next true ()))

variable [Fintype D] [DecidableEq D] {F : Alphabet D}

abbrev Promised (g : Gadget F) := Matches (onCover g) (CoverFamily.answers g)

theorem legal (g : Gadget F) : ∃ a, Promised g a := by
  obtain ⟨a,h⟩ := Encoding.valid F
  exact ⟨a,fun c => h (g.expand c)⟩

theorem solver_on_cover (g : Gadget F) {T : Four D}
    (e : ∀ c : Cover, c.value T = c.value g.eval)
    (R : Presentation ℂ)
    (hR : ∀ i : Fin (Coordinates.dim F),
      Fractional R.map (((Coordinates.powers F).gen : ℂ)^i.val)) :
    Solver true (Promised g) R (padded T) := by
  intro Y code H h
  have v := Exact.decode R (g := fun y => g.expand (H y).removed)
    hR (CoverFamily.query g h.removed)
  apply (((Exact.nat code R.basis R.map (Fintype.card D)).pow h.circles).mul v).cong
  intro y
  rw [Net.remove_value,e,Diagram.partition_expand]

theorem supply_of_values (g : Gadget F) {T : Four D}
    (e : ∀ c : Cover, c.value T = c.value g.eval) :
    Supply true (Promised g) (Set.range (padded T)) := by
  let z := fun i : Fin (Coordinates.dim F) => ((Coordinates.powers F).gen : ℂ)^i.val
  refine ⟨Set.range z,Set.finite_range z,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have h : IsAlgebraic ℚ ((Coordinates.powers F).gen : ℂ) :=
      IsAlgebraic.algHom (Coordinates.subfield F).val
        (Algebra.IsAlgebraic.isAlgebraic (Coordinates.powers F).gen)
    exact h.pow _
  · intro R h
    exact Solver.pool (solver_on_cover g e R (fun i => h (z i) ⟨i,rfl⟩))

theorem supply_on_cover (g : Gadget F) {T : Four D}
    (h : T ∈ closure (Gauge.orbit g.eval)) :
    Supply true (Promised g) (Set.range (padded T)) :=
  supply_of_values g (Gauge.closure_invariant h)

end Holant.Cook.Directed
