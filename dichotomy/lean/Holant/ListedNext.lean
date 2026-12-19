import Holant.ListedHeights
import Holant.ListedMove
import Holant.ListedAction

/-! Compiling the rational step over a varying finite field. -/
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

variable {u : ∀ x, Program.Mark (S x).P} {c : ∀ x, (S x).C} {a : X → D}
  (s : LP.Solver) (h : InputData enc S)
  (hu : Read enc (fun x => (S x).atlas.marks) u)
include h

theorem InputData.split_test : Tests enc (fun x => (S x).splits s) :=
  Book.any h.catalog.marks (f := fun x => (S x).wins s) (fun r _ hr hw => (h.again r hr).probe.witness s hw)

theorem InputData.mark (hs : ∀ x, (S x).splits s) :
    Read enc (fun x => (S x).atlas.marks) (fun x => (S x).chosen s (hs x)) :=
  Book.select h.catalog.marks (f := fun x => (S x).wins s) hs (fun r _ hr hw => (h.again r hr).probe.witness s hw)

theorem InputData.prices : Weights enc S (fun x => (S x).price s) := by
  constructor
  intro Y code r c a hr hc ha
  have e := Book.join hc (Book.fixed_read ((h.labels r c hr hc).map₂ ha (fun f i => f i)))
  exact (h.again r hr).probe.scalar.optimal s e

theorem InputData.thin_bits : Read enc (fun x => (S x).record) (fun x => (S x).thin s) := by
  refine h.store h.labels ?_
  intro Y code r v t hr hv ht
  exact ((h.prices s).read r hr).grade (h.again r hr) hv ht (f := fun y => (S (r y)).table)
    (h.entries r _ _ hr hv ht)

include hu in
theorem InputData.heights : Weights enc S (fun x => (S x).height s (u x)) :=
  ⟨fun r _ _ hr hc ha => (h.again r hr).height_bits s (hu.read r hr) hc ha⟩

set_option maxHeartbeats 650000 in
include hu in
theorem InputData.refine_bits :
    Read enc (fun x => (S x).record) (fun x => (S x).refineState s (u x)) := by
  have a := h.heights s hu
  apply h.store
  · exact fun r _ hr hc => (a.read r hr).refinement (h.again r hr) hc
  intro Y code r v t hr hv ht
  have k := h.again r hr
  have b := k.local_frames s (hu.read r hr) hv
  have m := k.act hv (b := fun y => (S (r y)).frames s (u (r y))) b ht
  exact (a.read r hr).grade k hv ht
    (f := fun y => Many.Local.act (S (r y)).pin
      (gauge (S (r y)).label ((S (r y)).frames s (u (r y)))) (S (r y)).table) m

theorem InputData.move_bits : Read enc (fun x => (S x).record) (fun x => (S x).move s) := by
  apply Tape.cases _ (h.split_test s)
  · let T := {x // (S x).splits s}
    have k := h.again (Subtype.val : T → X) (code := fun y => enc y.val) (.identity _)
    have m := k.mark s (fun y => y.property)
    exact (k.refine_bits s m).cong fun y => by rw [move,dite_eq_left y.property]
  let T := {x // ¬(S x).splits s}
  have k := h.again (Subtype.val : T → X) (code := fun y => enc y.val) (.identity _)
  apply Tape.cases _ (k.rigid s)
  · exact (k.initial.read Subtype.val (.identity _)).cong fun y => by
      rw [move,dite_eq_right y.val.property,ite_eq_left y.property]
  exact ((k.thin_bits s).read Subtype.val (.identity _)).cong fun y => by
    rw [move,dite_eq_right y.val.property,ite_eq_right y.property]

end Data
end Holant.Channel.Filtration
