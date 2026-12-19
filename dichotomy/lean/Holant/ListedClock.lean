import Holant.ListedState
import Holant.MachineElement

/-! Bit length of the mutable tables and a unary clock for the flag procedure. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D)

def clock := Fintype.card d.C * Fintype.card D ^ 2 * (Fintype.card (Cells D d.I) + 1) +
  Fintype.card (Cells D d.I)

def space := 2 * (d.wires.entries.length * (2 * Fintype.card (D → D) + 1)) + 1 +
  d.cells.entries.length * (2 * d.q + 1)

omit [Nonempty D] in
theorem record_bound (z : d.State) : (d.record.name z).length ≤ d.space := by
  change (Encoding.push (d.labBook.name z.1) (d.valBook.name z.2)).length ≤ d.space
  rw [Encoding.push_length,space]
  apply Nat.add_le_add
  · refine Nat.add_le_add ?_ le_rfl
    apply Nat.mul_le_mul_left
    rw [labBook,function_code]
    apply vector_size
    intro i
    simp only [Book.fixed,ofEquiv,Encoding.unary,List.length_replicate]
    exact Nat.le_of_lt (Fin.isLt _)
  · change ((functions d.cells (fun _ => d.k)).name (fun a => z.2 a.1 a.2)).length ≤ _
    rw [function_code]
    apply vector_size
    intro i
    simp only [k,ofEquiv,Encoding.unary,List.length_replicate]
    exact Nat.le_of_lt (Fin.isLt _)

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable (h : InputData enc S)
include h

omit [DecidableEq D] [Nonempty D] in
theorem InputData.clock : Counts enc (fun x => (S x).clock) := by
  have e : Counts enc (fun x => Fintype.card (S x).C) :=
    h.wires.count.cong (Book.length (fun x => (S x).wires))
  have n : Counts enc (fun x => Fintype.card (Cells D (S x).I)) :=
    h.cells.count.cong (Book.length (fun x => (S x).cells))
  exact ((e.mul (.const _ (Fintype.card D ^ 2))).mul (n.add (.const _ 1))).add n

omit [Nonempty D] in
theorem InputData.space : Counts enc (fun x => (S x).space) := by
  have a : Counts enc (fun x => 2) := .const _ _
  exact ((a.mul (h.wires.count.mul (.const _ (2 * Fintype.card (D → D) + 1)))).add
    (.const _ 1)).add (h.cells.count.mul ((a.mul h.ops.clock).add (.const _ 1)))

end Data
end Holant.Channel.Filtration
