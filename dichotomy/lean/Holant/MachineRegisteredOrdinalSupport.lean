import Holant.MachineRegisteredOrdinalNaming

/-! The numerical register reads just the chosen packet index at each
wire.  Its value after a reset is the product table restricted by the
local sector tests.  This calculation also applies to zero wires and
to a frame with no vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Quadratic.Mixed.Frame
open scoped Classical

variable {A K J : Type} [Field K] [DecidableEq K] {d b : ℕ} (F : Frame A K d b)

/-- Pull the frame coefficient through a possibly redundant numerical
encoding. The value of the table outside the packet is immaterial. -/
theorem line_of_packet (row : A) (test : Prop) [Decidable test]
    (active : (F.decode row).isSome = true ↔ test)
    (index : Label F.D F.B → J) (read : J)
    (hit : ∀ z,F.decode row = some z → read = index z)
    (table : J → K) (encoded : ∀ z,F.line (F.encode z) = table (index z)) :
    F.line row = if test then table read else 0 := by
  cases h : F.decode row with
  | none =>
    have absent : ¬test := fun t => by
      have eq := active.mpr t
      rw [h] at eq
      contradiction
    simp [line,h,absent]
  | some z =>
    have present : test := active.mp (by rw [h]; rfl)
    rw [ite_eq_left present,hit z h,(F.inverse row z).mp h,encoded]

end Holant.Quadratic.Mixed.Frame

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open ClassicalSum Oracle.RegisteredReset
open scoped Classical

variable {K J : Type} [Field K] [Fintype J] [DecidableEq J] {n m d b : ℕ}
  (R : Register K) (place : Fin R.n ↪ J)
  (profile : J → Ordinal.Sizes n m) (tag : J → Fin n) (count : Fin R.n → ℕ)
  (short : ∀ i,count i ≤ (profile (place i) (tag (place i))).val + 1)
  (matching : ∀ i,R.G i × R.B i ≃ Fin (count i))
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)

local notation "N₀" => (Register.ordinalNaming R place profile tag count short matching hd hb)

variable (row : ∀ j,Ordinal.Letter (profile j)) (accept : J → Prop)
  (off : ∀ j,j ∉ Set.range place →
    (accept j ↔ Ordinal.selected (profile j) (tag j) (row j) = 0))
  (on : ∀ i,accept (place i) ↔
    (Ordinal.selected (profile (place i)) (tag (place i)) (row (place i))).val < count i)

include off on in
theorem ordinalNaming_accept :
    ((N₀).decode ((Ordinal.reset profile tag).reset row)).isSome = true ↔ ∀ j,accept j := by
  rw [R.ordinalNaming_reset_active]
  constructor
  · rintro ⟨outside,inside⟩ j
    by_cases member : j ∈ Set.range place
    · obtain ⟨i,rfl⟩ := member
      exact (on i).mpr (inside i)
    · exact (off j member).mpr (outside j member)
  · exact fun h => ⟨fun j absent => (off j absent).mp (h j),fun i => (on i).mp (h (place i))⟩

variable [DecidableEq K]

theorem ordinalNaming_line_fixed
    (live : (R.assemble N₀).line row ≠ 0) :
    (Ordinal.reset profile tag).reset row = row := by
  cases h : (N₀).decode row with
  | none => exact (live (by simp [Frame.line,assemble,h])).elim
  | some z =>
    rw [((N₀).inverse row z).mp h]
    exact R.ordinalNaming_fixed place profile tag count short matching hd hb z

include off on in
theorem ordinalNaming_line (table : (∀ i,Fin (count i)) → K)
    (encoded : ∀ z,(R.assemble N₀).line ((N₀).encode z) = table (fun i => matching i (z i))) :
    (R.assemble N₀).line ((Ordinal.reset profile tag).reset row) =
      if ∀ j,accept j then
        table (fun i => Ordinal.packetIndex (profile (place i)) (tag (place i))
          (R.ordinalPacketLive count matching i) (row (place i)))
      else 0 := by
  apply (R.assemble N₀).line_of_packet _ _
    (R.ordinalNaming_accept place profile tag count short matching hd hb row accept off on)
    (fun z i => matching i (z i)) _ _ table encoded
  exact fun z eq => funext (R.ordinalNaming_reset_index place profile tag count short
    matching hd hb row z eq)

include off on in
theorem ordinalNaming_line_support {V : Type} [Fintype V]
    (factor : V → (∀ i,Fin (count i)) → K)
    (encoded : ∀ z,(R.assemble N₀).line ((N₀).encode z) =
      ∏ v,factor v (fun i => matching i (z i))) :
    (R.assemble N₀).line ((Ordinal.reset profile tag).reset row) ≠ 0 ↔
      (∀ j,accept j) ∧ ∀ v,factor v (fun i => Ordinal.packetIndex (profile (place i))
        (tag (place i)) (R.ordinalPacketLive count matching i) (row (place i))) ≠ 0 := by
  rw [R.ordinalNaming_line place profile tag count short matching hd hb row accept off on
    (fun z => ∏ v,factor v z) encoded]
  by_cases h : ∀ j,accept j <;> simp [h,Finset.prod_ne_zero_iff]

end Holant.Quadratic.Mixed.WeylNetwork.Register
