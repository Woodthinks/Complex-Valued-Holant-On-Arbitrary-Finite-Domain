import Holant.ListedNode
import Holant.ChannelFlagIteration
import Holant.MachineTraverse

/-! A flag iteration stores only the partition and the current finite-field tables. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D)

abbrev State := (d.C → D → D) × Input d.K D d.I
def start : d.State := (d.label,d.table)
def loadState (z : d.State) : Data D := { d with label := z.1, table := z.2 }
def cells : Book (Physical.Cells D d.I) := Book.sigma d.nodes d.localTable
def labBook := functions d.wires (fun _ => Book.fixed (D → D))
def valBook : Book (Input d.K D d.I) := (functions d.cells (fun _ => d.k)).transport
  { toFun := fun a v t => a ⟨v,t⟩
    invFun := fun f x => f x.1 x.2
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
def record : Book d.State := prod d.labBook d.valBook

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable {z : ∀ x, (S x).State} (h : InputData enc S)
include h

omit [DecidableEq D] [Nonempty D] in
theorem InputData.cells : Listable enc (fun x => (S x).cells) :=
  list_sigma h.nodes (fun r _ hr hv => (h.again r hr).labels_list hv)

omit [Nonempty D] in
theorem InputData.store
    (p : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (c : ∀ y, (S (r y)).C),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires) c →
      Tests code (fun y => (z (r y)).1 (c y)))
    (f : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, (S (r y)).W)
      (t : ∀ y, (S (r y)).I (v y) → D),
      Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).nodes) v →
      Read code (fun y => (S (r y)).localTable (v y)) t →
      (order (S ∘ r)).Val code (fun y => (z (r y)).2 (v y) (t y))) :
    Read enc (fun x => (S x).record) z := by
  have l : Read enc (fun x => (S x).labBook) (fun x => (z x).1) := by
    apply Book.tabulate h.wires
    exact fun r c hr hc => Book.fixed_read (p r c hr hc)
  have u : Read enc (fun x => functions (S x).cells (fun _ => (S x).k))
      (fun x a => (z x).2 a.1 a.2) := by
    apply Book.tabulate h.cells
    exact fun r _ hr ha => f r _ _ hr (Book.first ha) (Book.second ha)
  exact l.build.field u.build

omit [Nonempty D] in
theorem InputData.initial : Read enc (fun x => (S x).record) (fun x => (S x).start) :=
  h.store h.labels h.entries

omit [Nonempty D] in
theorem InputData.load (hz : Read enc (fun x => (S x).record) z) :
    InputData enc (fun x => (S x).loadState (z x)) := by
  refine ⟨h.ops,h.wires,h.nodes,h.bound,h.pos,h.pin,?_,?_⟩
  · intro Y code r c hr hc
    have k := Book.lookup (h.wires.read r hr) ((Book.left hz).read r hr) hc
    let : Nonempty (D → D) := ⟨id⟩
    exact Book.known k
  intro Y code r v t hr hv ht
  have b : Read enc (fun x => functions (S x).cells (fun _ => (S x).k))
      (fun x a => (z x).2 a.1 a.2) := Book.right hz
  have i : Read code (fun y => (S (r y)).cells) (fun y => ⟨v y,t y⟩) := Book.bind hv ht
  exact Book.lookup (h.cells.read r hr) (b.read r hr) i

end Data
end Holant.Channel.Filtration
