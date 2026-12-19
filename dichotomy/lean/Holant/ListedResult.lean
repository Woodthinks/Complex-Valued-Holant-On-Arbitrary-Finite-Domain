import Holant.ListedIteration
import Holant.ListedNext

/-!
# A uniform polynomial-time flag reduction

The field, graph and supported entries may all vary with the input.
The program stores the current block labels and local tables. Bounds
on these records hold at every step, independently of the LP certificates.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Data D}
  {v : ∀ x, (S x).W} {i : ∀ x, (S x).I (v x)}
  {e : ∀ x, (S x).C × D}

variable (s : LP.Solver) (h : InputData enc S)
include h

theorem InputData.finish :
    Read enc (fun x => (S x).record) (fun x => (S x).result s) := by
  let f := fun x k => ((S x).advance s)^[k] (S x).start
  refine Tape.scan (b := fun x => (S x).record.name) f h.clock h.initial ?_
    h.space.size (fun x _ _ => (S x).record_bound _)
  intro Y code r k _ hr _ hz
  have l := (h.again r hr).load (z := fun y => f (r y) (k y)) hz
  exact (l.move_bits s).cong (fun y =>
    (Function.iterate_succ_apply' ((S (r y)).advance s) (k y) (S (r y)).start).symm)

theorem InputData.output :
    InputData enc (fun x => (S x).loadState ((S x).result s)) :=
  h.load (h.finish s)

include s in
theorem InputData.reduce [∀ x, DecidableEq (S x).C]
    (g : ∀ x, Graded (S x).pin (S x).label (S x).table) :
    ∃ z : ∀ x, (S x).State,
      InputData enc (fun x => (S x).loadState (z x)) ∧
      ∀ x, Packed.Below (Physical.pack (S x).pin (S x).table) (Physical.pack (S x).pin (z x).2) ∧
        Packed.Closed (Physical.pack (S x).pin (z x).2) :=
  ⟨_,h.output s,fun x => (S x).closed s (g x)⟩

end Data
end Holant.Channel.Filtration
