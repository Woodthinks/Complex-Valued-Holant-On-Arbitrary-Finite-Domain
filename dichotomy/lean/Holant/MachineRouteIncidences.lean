import Holant.MachinePortProduct
import Holant.MachineCycleVisits

/-! Decode a formal end into its physical wire, incidence and padded
slot. The incidence inventory comes from the input vertex records.
Both sides of a loop are addressed through the same inverse port map. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} [Fintype D]

def incidenceBook (d : Data D) : Book (Σ v,d.I v) := Book.sigma d.nodes d.pos

def formalSize (d : Data D) (a : ℕ) : ℕ := d.wires.entries.length * a

def formalWire (d : Data D) {a : ℕ} (s : End (d.formalSize a)) : d.C :=
  d.wires.order.symm (finProdFinEquiv.symm s.1).1

def formalSlot (d : Data D) {a : ℕ} (s : End (d.formalSize a)) : Fin a :=
  (finProdFinEquiv.symm s.1).2

def formalIncidence (d : Data D) {a : ℕ} (s : End (d.formalSize a)) : Σ v,d.I v :=
  d.pin.symm (d.formalWire s,s.2)

def formalFlip {n : ℕ} (s : End n) : End n := (s.1,!s.2)

def formalVisit (d : Data D) {a : ℕ} (s t : End (d.formalSize a)) : Prop :=
  (d.formalIncidence s).1 = (d.formalIncidence (formalFlip t)).1 ∧ s ≠ formalFlip t

variable {X : Type} {enc : X → Word} {S : X → Data D}

theorem InputData.incidences (h : InputData enc S) :
    Listable enc (fun x => (S x).incidenceBook) :=
  Book.list_sigma h.nodes (fun r v hr hv => h.pos r v hr hv)

def incidenceIndex (S : X → Data D) : Oracle.Index (fun x => Σ v,(S x).I v) :=
  ⟨fun x => (S x).incidenceBook.entries.length,fun x => (S x).incidenceBook.order⟩

theorem InputData.incidence_clock (h : InputData enc S) :
    (incidenceIndex S).Clock false (fun _ => True) enc :=
  h.incidences.count

theorem InputData.incidence_name (h : InputData enc S) {i : ∀ x,Σ v,(S x).I v}
    (hi : (incidenceIndex S).Item false (fun _ => True) enc i) :
    Read enc (fun x => (S x).incidenceBook) i := by
  refine (Book.at_slot h.incidences (fun x => (incidenceIndex S).slot x (i x)) hi.ordinal).cong ?_
  intro x
  exact ((incidenceIndex S).slot x).symm_apply_apply (i x)

theorem InputData.incidence_opposite (h : InputData enc S) {i : ∀ x,Σ v,(S x).I v}
    (hi : (incidenceIndex S).Item false (fun _ => True) enc i) :
    (incidenceIndex S).Item false (fun _ => True) enc
      (fun x => (S x).pin.symm (((S x).pin (i x)).1,!((S x).pin (i x)).2)) := by
  have names := h.incidence_name hi
  obtain ⟨he,hs⟩ := h.pin id (fun x => (i x).1) (fun x => (i x).2) (.identity _)
    (Book.first names) (Book.second names)
  have r := h.readEnd he (hs.map Bool.not)
  exact Book.listed h.incidences (r.cong (fun x => by rcases i x with ⟨u,j⟩; rfl))

theorem InputData.formal_size (h : InputData enc S) (a : ℕ) :
    Counts enc (fun x => (S x).formalSize a) :=
  h.wires.count.mul (.const _ a)

theorem InputData.formal_end (h : InputData enc S) {a : ℕ}
    {s : ∀ x,End ((S x).formalSize a)} (hs : Tape enc (fun _ => endCode) s) :
    Read enc (fun x => (S x).incidenceBook) (fun x => (S x).formalIncidence (s x)) ∧
      Counts enc (fun x => ((S x).formalSlot (s x)).val) := by
  have hi := hs.fst.finite
  exact ⟨h.readEnd (Book.at_slot h.wires (fun x => (finProdFinEquiv.symm (s x).1).1)
    (hi.div (.const _ a))) hs.snd.bool,hi.mod (.const _ a)⟩

def vertexWires (d : Data D) (v : d.W) : List d.C :=
  (d.pos v).entries.map (Physical.edge d.pin v)

omit [Fintype D] in
theorem vertexWires_length (d : Data D) (v : d.W) :
    (d.vertexWires v).length = Fintype.card (d.I v) := by
  rw [vertexWires,List.length_map]
  exact Book.length (fun _ : Unit => d.pos v) ()

theorem InputData.vertex_wires (h : InputData enc S) {v : ∀ x,(S x).W}
    (hv : Read enc (fun x => (S x).nodes) v) :
    Tape enc (fun x => Tape.array (S x).wires.name) (fun x => (S x).vertexWires (v x)) := by
  apply (h.pos id v (.identity _) hv).map
  intro Y code r i hr hi
  exact (h.pin r (fun y => v (r y)) i hr (hv.read r hr) hi).1

theorem InputData.formal_scope (h : InputData enc S) {a : ℕ}
    {s : ∀ x,End ((S x).formalSize a)} (hs : Tape enc (fun _ => endCode) s) :
    Tape enc (fun x => Tape.array (S x).wires.name)
      (fun x => (S x).vertexWires ((S x).formalIncidence (s x)).1) :=
  h.vertex_wires (Book.first (h.formal_end hs).1)

theorem InputData.formal_visit (h : InputData enc S) {a : ℕ}
    {s t : ∀ x,End ((S x).formalSize a)}
    (hs : Tape enc (fun _ => endCode) s) (ht : Tape enc (fun _ => endCode) t) :
    Tests enc (fun x => (S x).formalVisit (s x) (t x)) := by
  have flip : Tape enc (fun _ => endCode) (fun x => formalFlip (t x)) :=
    ht.fst.of_pair (Tape.of_bool (ht.snd.bool.map Bool.not))
  exact (Book.eq (Book.first (h.formal_end hs).1) (Book.first (h.formal_end flip).1)).and
    ((hs.eq flip (fun _ => end_unique)).not)

end Holant.Channel.Filtration.Data
