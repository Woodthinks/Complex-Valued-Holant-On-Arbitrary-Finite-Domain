import Holant.ListedRigid
import Holant.ListedBasis

/-! The actual local data, before constructing any linear program. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

structure Data (D : Type) where
  K : Type
  [field : Field K]
  [size : Fintype K]
  q : ℕ
  code : K ≃ Fin q
  C : Type
  W : Type
  I : W → Type
  [edges : Fintype C]
  [vertices : Fintype W]
  [ports : ∀ v, Fintype (I v)]
  [portEq : ∀ v, DecidableEq (I v)]
  wires : Book C
  nodes : Book W
  pos : ∀ v, Book (I v)
  pin : (Σ v, I v) ≃ C × Bool
  label : C → D → D
  table : Input K D I

attribute [instance] Data.field Data.size Data.edges Data.vertices Data.ports Data.portEq

namespace Data
variable (d : Data D)
abbrev k := Book.ofEquiv d.code
abbrev localTable (v : d.W) := functions (d.pos v) (fun _ => Book.fixed D)
abbrev origin (e : d.C × D) := Fiber.standard d.K (d.label e.1) e.2
abbrev flag (e : d.C × D) := FrameBook.basis d.k (d.origin e)
abbrev tester (e : d.C × D) := FrameBook.testers d.k (d.origin e)
abbrev occurrences (v : d.W) := Book.prod (d.pos v) (Book.fixed D)
abbrev P := patch d.pin d.label d.table
abbrev vertexFrames (v : d.W) :=
  functions (d.occurrences v) fun j => d.flag ((d.P v).edge j)

def atlas : Atlas where
  K := d.K
  W := d.W
  E := d.C × D
  V := Family d.K d.label
  G := d.P
  nodes := d.nodes
  blocks := Book.prod d.wires (Book.fixed D)
  tests := d.tester
  occ := d.occurrences
  pos := d.pos
  labels := d.localTable
  charts := d.vertexFrames

variable {X Y : Type} {enc : X → Word} {code : Y → Word}

def order (S : X → Data D) : Oracle.Index (fun x => (S x).K) :=
  ⟨fun x => (S x).q,fun x => (S x).code⟩

structure InputData (enc : X → Word) (S : X → Data D) : Prop where
  ops : (order S).Algebra enc
  wires : Listable enc (fun x => (S x).wires)
  nodes : Listable enc (fun x => (S x).nodes)
  bound : ∃ N, ∀ x v, Fintype.card ((S x).I v) ≤ N
  pos : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).W),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).nodes) v →
    Listable code (fun y => (S (r y)).pos (v y))
  pin : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).W)
    (i : ∀ y, (S (r y)).I (v y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).nodes) v →
    Read code (fun y => (S (r y)).pos (v y)) i →
    Read code (fun y => (S (r y)).wires) (fun y => edge (S (r y)).pin (v y) (i y)) ∧
    Tests code (fun y => dual (S (r y)).pin (v y) (i y))
  labels : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (e : ∀ y, (S (r y)).C),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires) e →
    Tests code (fun y => (S (r y)).label (e y))
  entries : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).W)
    (t : ∀ y, (S (r y)).I (v y) → D),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).nodes) v →
    Read code (fun y => (S (r y)).localTable (v y)) t →
    (order (S ∘ r)).Val code (fun y => (S (r y)).table (v y) (t y))

variable {S : X → Data D}

omit [DecidableEq D] [Nonempty D] in
theorem InputData.read (h : InputData enc S) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) : InputData code (S ∘ r) := by
  obtain ⟨N,p⟩ := h.bound
  exact ⟨h.ops.read r hr,h.wires.read r hr,h.nodes.read r hr,⟨N,fun y => p (r y)⟩,
    fun s v hs => h.pos (r ∘ s) v (hr.read s hs),
    fun s v i hs => h.pin (r ∘ s) v i (hr.read s hs),
    fun s e hs => h.labels (r ∘ s) e (hr.read s hs),
    fun s v t hs => h.entries (r ∘ s) v t (hr.read s hs)⟩

end Data
end Holant.Channel.Filtration
