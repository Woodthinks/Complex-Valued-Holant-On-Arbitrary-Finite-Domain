import Holant.MachineFibrePhysicalLayout
import Holant.MachineFuseSearch
import Holant.ListRing

/-! A padded terminal point is an actual formal incidence and slot,
together with the independently selected head sector. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {a b : ℕ}

abbrev TerminalPoint (S : X → Data D) (a b : ℕ) (x : X) :=
  End ((S x).formalSize a) × Fin b

def terminalPointBook (x : X) : Book (TerminalPoint S a b x) :=
  Book.prod (endBook ((S x).formalSize a)) (Book.fin b)

def terminalPointIndex : Oracle.Index (TerminalPoint S a b) := Book.numbering terminalPointBook

theorem InputData.list_terminal_points (data : InputData enc S) :
    Listable enc (terminalPointBook (S := S) (a := a) (b := b)) :=
  Book.list_prod (list_ends (data.formal_size a)) (Book.list_fin (.const _ b))

theorem InputData.terminal_point_count (data : InputData enc S) :
    Counts enc (terminalPointIndex (S := S) (a := a) (b := b)).length :=
  data.list_terminal_points.count

theorem InputData.read_terminal_point {Y : Type} {source : Y → Word}
    (data : InputData enc S) (r : Y → X) (p : ∀ y,TerminalPoint S a b (r y))
    (hr : Computes source (fun y => enc (r y)))
    (hp : ((terminalPointIndex (S := S) (a := a) (b := b)).pull r).Item false (fun _ => True) source p) :
    Tape source (fun _ => endCode) (fun y => (p y).1) ∧
      Tape source (fun _ => Tape.number) (fun y => (p y).2) := by
  have h : Read source (fun y => terminalPointBook (S := S) (a := a) (b := b) (r y)) p :=
    (Book.item (data.list_terminal_points.read r hr)).mp hp
  exact ⟨h.build.fst,h.build.snd⟩

/-- Seed and edge testers are stated on decoded formal endpoints and
sector numbers; propagation uses their finite point index. -/
theorem InputData.terminal_point_program (data : InputData enc S)
    (seed : ∀ x,TerminalPoint S a b x → Prop)
    (step : ∀ x,TerminalPoint S a b x → TerminalPoint S a b x → Prop)
    (start : ∀ {Y : Type} {source : Y → Word} (r : Y → X) (p : ∀ y,TerminalPoint S a b (r y)),
      Computes source (fun y => enc (r y)) → Tape source (fun _ => endCode) (fun y => (p y).1) →
      Tape source (fun _ => Tape.number) (fun y => (p y).2) → Tests source (fun y => seed (r y) (p y)))
    (edge : ∀ {Y : Type} {source : Y → Word} (r : Y → X) (p q : ∀ y,TerminalPoint S a b (r y)),
      Computes source (fun y => enc (r y)) → Tape source (fun _ => endCode) (fun y => (p y).1) →
      Tape source (fun _ => Tape.number) (fun y => (p y).2) →
      Tape source (fun _ => endCode) (fun y => (q y).1) →
      Tape source (fun _ => Tape.number) (fun y => (q y).2) → Tests source (fun y => step (r y) (p y) (q y))) :
    Propagation.Program enc (terminalPointIndex (S := S) (a := a) (b := b)) seed step where
  count := data.terminal_point_count
  start := by
    let e := terminalPointIndex (S := S) (a := a) (b := b)
    have origin := e.origin (enc := enc) (ε := false) (ok := fun _ => True)
    have input := data.read_terminal_point Sigma.fst (fun z => z.2) origin e.element
    exact start Sigma.fst (fun z => z.2) origin input.1 input.2
  test := by
    intro Y source r p q hr hp hq
    have left := data.read_terminal_point r p hr hp
    have right := data.read_terminal_point r q hr hq
    exact edge r p q hr left.1 left.2 right.1 right.2

end Holant.Channel.Filtration.Data
