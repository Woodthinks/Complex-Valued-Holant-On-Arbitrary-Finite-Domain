import Holant.MachineFibreJointCoordinates

/-! Turn an actual input port and a terminal slot into the corresponding
formal fibre end, including the two separate ends of an input loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Tour Physical PhysicalLayout
open scoped Classical

variable {D : Type} [Fintype D] {a : ℕ}

def formalPortEnd (s : Data D) (v : s.W) (i : s.I v) (slot : Fin a) : FormalEnd s a :=
  (slotOnWire s (edge s.pin v i) slot,dual s.pin v i)

omit [Fintype D] in
theorem formalPortEnd_wire (s : Data D) (v : s.W) (i : s.I v) (slot : Fin a) :
    s.formalWire (formalPortEnd s v i slot) = edge s.pin v i :=
  congrArg Prod.fst (slotOnWire_place s (edge s.pin v i) slot)

omit [Fintype D] in
theorem formalPortEnd_slot (s : Data D) (v : s.W) (i : s.I v) (slot : Fin a) :
    s.formalSlot (formalPortEnd s v i slot) = slot :=
  congrArg Prod.snd (slotOnWire_place s (edge s.pin v i) slot)

omit [Fintype D] in
theorem formalPortEnd_incidence (s : Data D) (v : s.W) (i : s.I v) (slot : Fin a) :
    s.formalIncidence (formalPortEnd s v i slot) = ⟨v,i⟩ := by
  unfold formalIncidence
  rw [formalPortEnd_wire]
  change s.pin.symm (s.pin ⟨v,i⟩) = ⟨v,i⟩
  exact s.pin.symm_apply_apply _

variable {X : Type} {enc : X → Word} {S : X → Data D}

theorem InputData.formal_port_end (data : InputData enc S)
    {Y : Type} {code : Y → Word} (r : Y → X)
    (v : ∀ y,(S (r y)).W) (i : ∀ y,(S (r y)).I (v y)) (slot : Y → Fin a)
    (hr : Computes code (fun y => enc (r y)))
    (hv : Read code (fun y => (S (r y)).nodes) v)
    (hi : Read code (fun y => (S (r y)).pos (v y)) i)
    (hs : Counts code (fun y => (slot y).val)) :
    Tape code (fun _ => endCode) (fun y => formalPortEnd (S (r y)) (v y) (i y) (slot y)) := by
  obtain ⟨wire,side⟩ := data.pin r v i hr hv hi
  have ordinal := Book.listed (data.wires.read r hr) wire
  have number : Counts code (fun y => (formalPortEnd (S (r y)) (v y) (i y) (slot y)).1.val) := by
    apply ((ordinal.mul (.const _ a)).add hs).cong
    intro y
    change _ = (slot y).val + a * ((S (r y)).wires.order (edge (S (r y)).pin (v y) (i y))).val
    rw [mul_comm,add_comm]
  exact Tape.of_pair number (Tape.of_bool side)

end Holant.Channel.Filtration.Data
