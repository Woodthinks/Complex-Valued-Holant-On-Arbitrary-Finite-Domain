import Holant.MachineRegisteredOrdinal

/-! A register word in the physical sector tuple alphabet. Its support
after resetting the unused sectors depends only on the selected digits,
even when several physical words have identical selected digits. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.RegisteredReset.Ordinal
open scoped Classical

variable {n m k : ℕ} (s : Sizes n m) (t : Fin n) (u : Letter s)

theorem selected_clear : selected s t (clear s t u) = selected s t u := by
  simp [selected,clear]

theorem clear_zero_iff : clear s t u = zeroLetter s ↔ selected s t u = 0 := by
  constructor
  · intro h
    rw [← selected_clear s t u,h]
    simp [selected,zeroLetter,blank]
  · intro h
    change number s u t = blank s t at h
    simp [clear,h,zeroLetter]

theorem clear_pack_iff (short : k ≤ (s t).val + 1) :
    (∃ i,clear s t u = pack s t short i) ↔ (selected s t u).val < k := by
  constructor
  · rintro ⟨i,h⟩
    rw [← selected_clear s t u,h,selected_pack]
    exact i.isLt
  · intro h
    exact ⟨⟨_,h⟩,rfl⟩

theorem packetIndex_clear (live : 0 < k) :
    packetIndex s t live (clear s t u) = packetIndex s t live u := by
  simp only [packetIndex,selected_clear]

end Holant.Oracle.RegisteredReset.Ordinal

namespace Holant.Quadratic.Mixed.WeylNetwork.Register
open ClassicalSum Oracle.RegisteredReset
open scoped Classical

variable {K J : Type} [Field K] {n m d b : ℕ}
  (R : Register K) (place : Fin R.n ↪ J)
  (profile : J → Ordinal.Sizes n m) (tag : J → Fin n) (count : Fin R.n → ℕ)
  (short : ∀ i,count i ≤ (profile (place i) (tag (place i))).val + 1)
  (matching : ∀ i,R.G i × R.B i ≃ Fin (count i))
  (hd : ∀ i,Fintype.card (R.G i) ≤ d)
  (hb : ∀ v,Fintype.card (State R.p R.G v) ≤ b)

def ordinalNaming : R.Naming (∀ j,Ordinal.Letter (profile j)) d b :=
  R.physicalNaming place
    (fun i => (matching i).toEmbedding.trans
      (Ordinal.pack (profile (place i)) (tag (place i)) (short i)))
    (fun j => Ordinal.zeroLetter (profile j)) hd hb

include matching in
theorem ordinalPacketLive (i : Fin R.n) : 0 < count i :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (matching i (0,0)).isLt

theorem ordinalNaming_index (row : ∀ j,Ordinal.Letter (profile j))
    (z : Label R.G R.B)
    (decoded : (R.ordinalNaming place profile tag count short matching hd hb).decode row = some z)
    (i : Fin R.n) :
    Ordinal.packetIndex (profile (place i)) (tag (place i))
      (R.ordinalPacketLive count matching i) (row (place i)) = matching i (z i) := by
  let N := R.ordinalNaming place profile tag count short matching hd hb
  have eq : row = N.encode z := (N.inverse row z).mp decoded
  rw [eq]
  unfold N ordinalNaming
  rw [R.physicalNaming_at]
  exact Ordinal.packetIndex_pack _ _ (short i) _ (matching i (z i))

variable [Fintype J] [DecidableEq J]

theorem ordinalNaming_fixed (z : Label R.G R.B) :
    (Ordinal.reset profile tag).reset
      ((R.ordinalNaming place profile tag count short matching hd hb).encode z) =
      (R.ordinalNaming place profile tag count short matching hd hb).encode z := by
  funext j
  rw [Ordinal.cell,ordinalNaming]
  by_cases h : j ∈ Set.range place
  · obtain ⟨i,rfl⟩ := h
    rw [R.physicalNaming_at]
    exact Ordinal.clear_pack _ _ (short i) (matching i (z i))
  · rw [R.physicalNaming_outside _ _ _ _ _ z j h]
    exact Ordinal.clear_zero _ _

/-- Support of a repeated name is a product of local conditions.
Outside a solver wire the selected digit must be zero. On a solver
wire it must belong to the initial interval occupied by the packet. -/
theorem ordinalNaming_reset_active (row : ∀ j,Ordinal.Letter (profile j)) :
    ((R.ordinalNaming place profile tag count short matching hd hb).decode
        ((Ordinal.reset profile tag).reset row)).isSome = true ↔
      (∀ j,j ∉ Set.range place → Ordinal.selected (profile j) (tag j) (row j) = 0) ∧
      (∀ i,(Ordinal.selected (profile (place i)) (tag (place i)) (row (place i))).val <
        count i) := by
  rw [ordinalNaming,R.physicalNaming_active_packets]
  simp only [Ordinal.cell,Ordinal.clear_zero_iff,Ordinal.clear_pack_iff]

theorem ordinalNaming_reset_index (row : ∀ j,Ordinal.Letter (profile j))
    (z : Label R.G R.B)
    (decoded : (R.ordinalNaming place profile tag count short matching hd hb).decode
        ((Ordinal.reset profile tag).reset row) = some z) (i : Fin R.n) :
    Ordinal.packetIndex (profile (place i)) (tag (place i))
      (R.ordinalPacketLive count matching i) (row (place i)) = matching i (z i) := by
  have found := R.ordinalNaming_index place profile tag count short matching hd hb _ z decoded i
  rw [Ordinal.cell,Ordinal.packetIndex_clear] at found
  exact found

end Holant.Quadratic.Mixed.WeylNetwork.Register
