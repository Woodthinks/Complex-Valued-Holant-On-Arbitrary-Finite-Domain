import Holant.MachineTerminalPortNativeProbe
import Holant.MachineTerminalPortJointWord

/-! The native tensor is read only after every independently selected
port sector is live. A dead port makes the complete query absent. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Transfer
open Oracle
open scoped Classical

variable {X : Type} {enc : X → Word} (active : X → Prop) (inside : {x // active x} → Prop)

def guardedLive (x : X) : Prop := ∃ h : active x,inside ⟨x,h⟩

theorem guardedLive_read (ha : Tests enc active)
    (hi : Tests (fun x : {x // active x} => enc x.val) inside) :
    Tests enc (guardedLive active inside) := by
  apply Known.cases active ha
  · exact hi.iff fun x => ⟨fun h => ⟨x.property,h⟩,fun h => by
      obtain ⟨p,h⟩ := h
      simpa only using h⟩
  · exact (Known.const _ False).iff fun x => by simp [guardedLive,x.property]

theorem guardedLive_active {x : X} (h : guardedLive active inside x) : active x := h.choose

theorem guardedLive_inside {x : X} (h : guardedLive active inside x) :
    inside ⟨x,h.choose⟩ := h.choose_spec

end Holant.Oracle.Transfer

namespace Holant.Oracle.Known

/-- Reassemble a test whose finite-control shape determines its
dependent tensor types. -/
theorem from_shape {X T : Type} {enc : X → Word} {shape : X → T} {p : X → Prop}
    (known : Tests enc shape)
    (each : ∀ t,Tests (fun x : {x // shape x = t} => enc x.val) (fun x => p x.val)) :
    Tests enc p := by
  intro Y code r hr out continuation
  apply known r hr out
  intro t
  let lift (y : {y // shape (r y) = t}) : {x // shape x = t} := ⟨r y.val,y.property⟩
  have available := (each t).read lift (hr.read Subtype.val (.identity _))
  apply available id (.identity _) (fun y => out y.val)
  intro result
  exact (continuation result).pullback (fun y :
      {y : {u // shape (r u) = t} // p (r y.val) = result} => ⟨y.val.val,y.property⟩)

end Holant.Oracle.Known
