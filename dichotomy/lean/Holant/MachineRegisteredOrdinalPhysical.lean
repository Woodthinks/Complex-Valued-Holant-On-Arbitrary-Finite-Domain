import Holant.MachineRegisteredOrdinalNaming

/-! Reindex a physical tuple by bounded sector numbers. Real sectors
may use arbitrary finite names. An absent sector has a single digit,
so adding it changes neither the physical tuple nor its cardinality. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.RegisteredReset.Ordinal
open Book
open scoped Classical

variable {n m k : ℕ} {J : Type} (place : J ↪ Fin n)

section Sizes

variable [NeZero m] (count : J → ℕ) (small : ∀ j,count j ≤ m)

def profile : Sizes n m := fun i =>
  if h : i ∈ Set.range place then
    ⟨count h.choose - 1,by
      have bound := small h.choose
      have positive : 0 < m := NeZero.pos m
      omega⟩
  else 0

theorem profile_at (positive : ∀ j,0 < count j) (j : J) :
    (profile place count small (place j)).val + 1 = count j := by
  have h : place j ∈ Set.range place := ⟨j,rfl⟩
  rw [profile,dite_eq_left h]
  change count h.choose - 1 + 1 = count j
  rw [place.injective h.choose_spec,Nat.sub_add_cancel (positive j)]

theorem profile_absent (i : Fin n) (h : i ∉ Set.range place) :
    (profile place count small i).val = 0 := by
  simp [profile,h]

end Sizes

variable (s : Sizes n m) (padded : ∀ i,i ∉ Set.range place → (s i).val = 0)

/-- Keep the real digits, which are the unique nontrivial part of this
dependent product. -/
def actualDigits : Letter s ≃ (∀ j,Fin ((s (place j)).val + 1)) :=
  (number s).trans (Equiv.ofBijective
    (fun u : Labels s => fun j => u (place j)) (by
      constructor
      · intro u v eq
        funext i
        by_cases h : i ∈ Set.range place
        · obtain ⟨j,rfl⟩ := h
          exact congrFun eq j
        · have size := padded i h
          exact Fin.ext (by have := (u i).isLt; have := (v i).isLt; omega)
      · intro row
        let digit (j : J) := Function.Embedding.refl (Fin ((s (place j)).val + 1))
        refine ⟨embedTuple (B := fun i => Fin ((s i).val + 1)) place digit (blank s) row,?_⟩
        funext j
        exact embedTuple_at (B := fun i => Fin ((s i).val + 1)) place digit (blank s) row j))

variable {A : J → Type} (name : ∀ j,Fin ((s (place j)).val + 1) ≃ A j)

/-- Exactly the physical names, with their order chosen independently
in each component. -/
def physical : Letter s ≃ (∀ j,A j) :=
  (actualDigits place s padded).trans (Equiv.piCongrRight name)

theorem physical_at (u : Letter s) (j : J) :
    physical place s padded name u j = name j (selected s (place j) u) := rfl

theorem physical_clear (u : Letter s) (j : J) :
    physical place s padded name (clear s (place j) u) j =
      physical place s padded name u j := by
  rw [physical_at,physical_at,selected_clear]

include name padded in
theorem physical_card [Fintype J] [∀ j,Fintype (A j)] :
    size s = Fintype.card (∀ j,A j) := by
  exact (Fintype.card_fin (size s)).symm.trans (Fintype.card_congr (physical place s padded name))

section Packet

variable {T B : Type} [Fintype B] (t : Fin n) (tag : B → T) (target : T)
  (count : Fintype.card B = (s t).val + 1)
  (packet : Fin k ≃ {a : B // tag a = target})

include count packet in
theorem packet_bound : k ≤ (s t).val + 1 := by
  rw [← count,← Fintype.card_fin k,Fintype.card_congr packet]
  exact Fintype.card_subtype_le _

include count in
/-- Put the entire tag fibre at the start of the ordinal alphabet.
Membership of a physical name in this fibre becomes one comparison. -/
theorem number_tagged :
    ∃ (short : k ≤ (s t).val + 1) (e : Fin ((s t).val + 1) ≃ B),
      (∀ i,e (Fin.castLE short i) = (packet i).val) ∧
      ∀ i,tag (e i) = target ↔ i.val < k := by
  let short := packet_bound s t tag target count packet
  let codes : Fin k ↪ B := packet.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  obtain ⟨e,eq⟩ := number_packet s t codes count short
  refine ⟨short,e,eq,fun i => ⟨fun active => ?_,fun h => ?_⟩⟩
  · obtain ⟨a,ha⟩ := packet.surjective ⟨e i,active⟩
    have hi : Fin.castLE short a = i := e.injective ((eq a).trans (congrArg Subtype.val ha))
    rw [← hi]
    exact a.isLt
  · let a : Fin k := ⟨i.val,h⟩
    have hi : e i = (packet a).val := eq a
    rw [hi]
    exact (packet a).property

/-- A singleton fibre uses zero for its distinguished identity name. -/
def identity_packet (a : B) (ha : tag a = target)
    (unique : ∀ b,tag b = target → b = a) : Fin 1 ≃ {b : B // tag b = target} where
  toFun _ := ⟨a,ha⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv b := Subtype.ext (unique b.val b.property).symm

end Packet
end Holant.Oracle.RegisteredReset.Ordinal
