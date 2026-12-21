import Holant.BinaryRows
import Holant.BinaryPairing
import Holant.BinaryWitness
import Holant.BinaryColumns

/-!
# The partition with the first exceptional arity

The record uses actual ordered diagrams. An absent arity means all even
outputs are pairing products. The upper bound is taken from one input label,
including the disjoint square of a label of odd arity.
-/

set_option autoImplicit false
namespace Holant.Framework
open Structure BinaryFactors

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

/-- Record the first arity as part of the cell, with no infinity sentinel. -/
def First : Option ℕ → Prop
  | none => ∀ n, ¬Witness F n
  | some n => LeastWitness F n

theorem first_unique : ∃! b, First F b := by
  classical
  by_cases h : ∃ n, Witness F n
  · have hw := Nat.find_spec h
    refine ⟨some (Nat.find h), ⟨hw, fun _ hn => Nat.find_min' h hn⟩, ?_⟩
    rintro (_ | n) hn
    · exact (hn _ hw).elim
    · exact congrArg some (Nat.le_antisymm (hn.2 _ hw) (Nat.find_min' h hn.1))
  · refine ⟨none, fun n hn => h ⟨n, hn⟩, ?_⟩
    rintro (_ | n) hn
    · rfl
    · exact (h ⟨n, hn.1⟩).elim

def ClassifiedAt (cell : Row × Column) (b : Option ℕ) : Prop :=
  InCell F cell ∧ First F b

theorem partition : ∃! data : (Row × Column) × Option ℕ, ClassifiedAt F data.1 data.2 := by
  obtain ⟨x, hx, ux⟩ := cell_partition F
  obtain ⟨b, hb, ub⟩ := first_unique F
  exact ⟨(x, b), ⟨hx, hb⟩, fun a ha => Prod.ext (ux _ ha.1) (ub _ ha.2)⟩

theorem four_iff : First F (some 4) ↔ Witness F 4 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hw => hw.1⟩⟩

theorem column_readout (c : Column) (b : Option ℕ) (h : First F b) :
    InColumn F c ↔
    match c with
    | .P => b = none
    | .Q => b = some 4 ∧ HasQ F
    | .T => b = some 4 ∧ ¬HasQ F
    | .H => ∃ n, b = some n ∧ 6 ≤ n := by
  have eq (x) (hx : First F x) := (first_unique F).unique h hx
  cases c
  · change InColumn F .P ↔ b = none
    exact ⟨fun hc => eq none hc, fun e => show First F none from e ▸ h⟩
  · constructor
    · rintro ⟨n, hn, hw⟩
      exact ⟨n, eq (some n) hw, hn⟩
    · rintro ⟨n, rfl, hn⟩
      exact ⟨n, hn, h⟩
  · exact ⟨fun hq => ⟨eq (some 4) ((four_iff F).mpr (witness_four_of_Q F hq)), hq⟩,
      fun p => p.2⟩
  · constructor
    · rintro ⟨hw, hn⟩
      exact ⟨eq (some 4) ((four_iff F).mpr hw), hn⟩
    · rintro ⟨rfl, hn⟩
      exact ⟨h.1, hn⟩

variable [Nonempty D]

/-- The whole infinite column P is decided on single inputs. -/
theorem pairing_inputs :
    First F none ↔ ∀ i, Factored (F.entry i) :=
  ⟨labels_of_P F, factored_column⟩

theorem first_bound {n : ℕ} (h : First F (some n)) :
    4 ≤ n ∧ Even n ∧
      ∃ i, ¬Factored (F.entry i) ∧ n ≤ evenSize (F.arity i) := by
  have bad : ¬∀ i, Factored (F.entry i) :=
    fun e => ((pairing_inputs F).mpr e) n h.1
  obtain ⟨i, hi⟩ := not_forall.mp bad
  obtain ⟨k, hk, le⟩ := witness_from_label F i hi
  exact ⟨h.1.1, h.1.2.1, i, hi, (h.2 k hk.1).trans le⟩

/-- Outside Q the directed test already passes. This statement has
no hypothesis about an evaluation algorithm. -/
theorem pass_of_cell {r : Row} {c : Column} {b : Option ℕ}
    (h : ClassifiedAt F (r, c) b) (hQ : c ≠ .Q) : Directed.Passes F :=
  passes_off_Q h.1.2 hQ

end Holant.Framework
