import Holant.Oracle
import Mathlib.Data.Fintype.Prod

/-!
# A layered Boolean circuit language

A gate is a DNF given by its list of full minterms. Each minterm reads
the previous layer's shared bits and four groups of data wires, namely
the top, previous, current and next positions of each bank. It also
receives the constant indicating position zero. Out-of-range data wires
are zero. The first layer uses constants or the input variable at the
corresponding position. The encoding lists every layer, cell and minterm.
For a fixed simulated machine the number of literals per minterm is fixed.
-/

set_option autoImplicit false

namespace Holant.Cook
open Oracle

/-- Presence bit and data bit, with 00 denoting a missing wire. -/
abbrev Cell := Bool × Bool

def cell : Option Bool → Cell
  | none => (false,false)
  | some b => (true,b)

def read (c : Cell) : Option Bool := if c.1 then some c.2 else none

@[simp] theorem read_cell (b : Option Bool) : read (cell b) = b := by
  cases b <;> rfl

abbrev Bank (m : ℕ) := Fin m → Cell

/-- The six blocks are first-position flag, shared control bits,
top cells, preceding cells, current cells, succeeding cells. -/
abbrev Window (n m : ℕ) := Bool × (Fin n → Bool) × Bank m × Bank m × Bank m × Bank m
abbrev Gate (n m : ℕ) := List (Window n m)

variable {n m k : ℕ}

def evaluate (g : Gate n m) (w : Window n m) : Bool := decide (w ∈ g)

/-- An arbitrary fixed truth table on a local neighborhood is compiled
to a disjunction of its satisfying minterms. -/
noncomputable def table (f : Window n m → Bool) : Gate n m :=
  (Finset.univ.filter (fun w => f w = true)).toList

@[simp] theorem evaluate_table (f : Window n m → Bool) (w : Window n m) :
    evaluate (table f) w = f w := by simp [evaluate,table]

structure Wires (n m : ℕ) where
  shared : Fin n → Bool
  data : Fin m → ℕ → Cell

def view (s : Wires n m) (p : ℕ) : Window n m :=
  (decide (p = 0),s.shared,fun i => s.data i 0,fun i => s.data i (p-1),
    fun i => s.data i p,fun i => s.data i (p+1))

structure Layer (n m k : ℕ) where
  shared : Fin n → Gate n m
  data : Fin m → Fin k → Gate n m × Gate n m

def advance (s : Wires n m) (L : Layer n m k) : Wires n m where
  shared i := evaluate (L.shared i) (view s 0)
  data i p :=
    if h : p < k then
      let gates := L.data i ⟨p,h⟩
      (evaluate gates.1 (view s p), evaluate gates.2 (view s p))
    else cell none

/-- Some b denotes a fixed bit, and none is the variable at this position.
Each variable is shared by all its occurrences. -/
def load (w : Word) (xs : List (Option Bool)) (p : ℕ) : Cell :=
  match xs[p]? with
  | none => cell none
  | some none => cell w[p]?
  | some (some b) => cell (some b)

structure Net (n m k : ℕ) where
  shared : Fin n → Bool
  inputs : Fin m → List (Option Bool)
  layers : List (Layer n m k)
  output : Gate n m

def Net.initial (N : Net n m k) (w : Word) : Wires n m where
  shared := N.shared
  data i := load w (N.inputs i)

def Net.eval (N : Net n m k) (w : Word) : Bool :=
  evaluate N.output (view (N.layers.foldl advance (N.initial w)) 0)

/-- Number of control wires, banks, cells per bank, and free variables.
All four parameters are part of the input. -/
abbrev Circuit := (n : ℕ) × (m : ℕ) × (k : ℕ) × ℕ × Net n m k

def arity (C : Circuit) : ℕ := C.2.2.2.1

def holds (C : Circuit) (w : Fin (arity C) → Bool) : Bool :=
  C.2.2.2.2.eval (List.ofFn w)

def satisfying (C : Circuit) : ℕ :=
  (Finset.univ.filter (fun w => holds C w = true)).card

def target (C : Circuit) : Word := (satisfying C).bits

end Holant.Cook

