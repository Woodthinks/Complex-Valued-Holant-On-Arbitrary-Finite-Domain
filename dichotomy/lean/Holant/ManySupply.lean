import Holant.ManyBypass
import Holant.ManyQuery
import Holant.CookBase
import Holant.MachineTuples

/-! Exact oracle simulation on covers of one fixed graph. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Oracle Orbit
open scoped Classical
variable {C D X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {H : X → Net (root C) Bool}

theorem bypass_program (h : Available ε ok enc H) :
    Provided ε ok enc (fun x => Bypass.removed (H x)) :=
  ⟨size_program (p := fun x => (H x).label) h.order h.tag,
    fun c => compress_program (fun x => (H x).label) (fun x => Bypass.edge (H x) c)
      h.order h.tag (h.next c ())⟩

theorem circle_program [Fintype C] (h : Available ε ok enc H) :
    Unary ε ok enc (fun x => Bypass.circles (H x)) :=
  Unary.sum_fixed (f := fun x c => Fintype.card (Free (Bypass.edge (H x) c) (H x).label))
    (fun c => free_program (fun x => (H x).label) (fun x => Bypass.edge (H x) c)
      h.order h.tag (h.next c ()))

variable [Fintype D] [DecidableEq D] {F : Alphabet D}

abbrev answers (G : Instance F) (b : Sheets (Color G)) := Encoding.target (expand G b)
abbrev Promised (G : Instance F) := Matches (onSheets G) (answers G)

theorem legal (G : Instance F) : ∃ a, Promised G a := by
  obtain ⟨a,h⟩ := Encoding.valid F
  exact ⟨a,fun b => h (expand G b)⟩

theorem query (G : Instance F) {b : X → Sheets (Color G)}
    (h : Provided true (Promised G) enc b) :
    Builds true (Promised G) enc (fun x => answers G (b x)) :=
  Builds.query b (query_code G h)
    (Encoding.answer_cost (g := fun x => expand G (b x)) (query_code G h))

theorem solver_on_cover (G : Instance F) {T : Op (Color G) D}
    (e : ∀ b : Sheets (Color G), b.value T = b.value (network G))
    (R : Presentation ℂ)
    (hR : ∀ i : Fin (Coordinates.dim F),
      Fractional R.map (((Coordinates.powers F).gen : ℂ)^i.val)) :
    Solver true (Promised G) R (padded T) := by
  intro Y code K h
  have v := Exact.decode R (g := fun y => expand G (Bypass.removed (K y)))
    hR (query G (bypass_program h))
  apply (((Exact.nat code R.basis R.map (Fintype.card D)).pow (circle_program h)).mul v).cong
  intro y
  rw [Bypass.remove_value,e,partition_expand]

theorem supply_of_values (G : Instance F) {T : Op (Color G) D}
    (e : ∀ b : Sheets (Color G), b.value T = b.value (network G)) :
    Supply true (Promised G) (start T) := by
  let z := fun i : Fin (Coordinates.dim F) => ((Coordinates.powers F).gen : ℂ)^i.val
  refine ⟨Set.range z,Set.finite_range z,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have h : IsAlgebraic ℚ ((Coordinates.powers F).gen : ℂ) :=
      IsAlgebraic.algHom (Coordinates.subfield F).val
        (Algebra.IsAlgebraic.isAlgebraic (Coordinates.powers F).gen)
    exact h.pow _
  · intro R h
    exact Solver.pool (solver_on_cover G e R (fun i => h (z i) ⟨i,rfl⟩))

theorem supply_on_cover (G : Instance F) {T : Op (Color G) D}
    (h : T ∈ closure (orbit (network G))) : Supply true (Promised G) (start T) :=
  supply_of_values G (closure_value h)

end Holant.Many
