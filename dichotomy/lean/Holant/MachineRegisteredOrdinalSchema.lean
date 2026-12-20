import Holant.MachineRegisteredOrdinal
import Holant.MachinePreparedRegistered

/-! Uniform physical line alphabets whose letters are the numbered
tuples of all sector names. Only bounded component sizes have to be
computed, independently of the input sector assignment. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.RegisteredReset.Ordinal
open Book
open scoped Classical

variable {J : Type} [Fintype J] [DecidableEq J] {n m w : ℕ}
  (book : Book J) (profile : J → Sizes n m)

def sort (width : m ^ n ≤ w) : Sorted (Routing.Alphabet w) :=
  book.numberedSort (fun j => size (profile j)) (fun j => (bound (profile j)).trans width)

def base : ∀ j,Letter (profile j) := fun j => zeroLetter (profile j)

theorem reset_base (tag : J → Fin n) :
    (reset profile tag).reset (base profile) = base profile := by
  funext j
  rw [cell]
  exact clear_zero _ _

variable {X : Type} {enc : X → Word} {I : X → Type}
  [∀ x,Fintype (I x)] [∀ x,DecidableEq (I x)]
  {books : ∀ x, Book (I x)} {profiles : ∀ x,I x → Sizes n m}

structure Reads (enc : X → Word) (books : ∀ x,Book (I x))
    (profiles : ∀ x,I x → Sizes n m) : Prop where
  names : Listable enc books
  profile : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,I (r y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => books (r y)) j →
      Tests code (fun y => profiles (r y) (j y))

omit [(x : X) → Fintype (I x)] [(x : X) → DecidableEq (I x)] in
theorem reads_of_counts [NeZero m] (names : Listable enc books)
    (counts : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,I (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => books (r y)) j →
      ∀ k,Counts code (fun y => (profiles (r y) (j y) k).val + 1)) :
    Reads enc books profiles where
  names := names
  profile r j hr hj := sizes_known _ (counts r j hr hj)

namespace Reads

variable (h : Reads enc books profiles)
include h

omit [(x : X) → Fintype (I x)] [(x : X) → DecidableEq (I x)] in
theorem read {Y : Type} {code : Y → Word} (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Reads code (fun y => books (r y)) (fun y => profiles (r y)) where
  names := h.names.read r hr
  profile t j ht hj := h.profile (r ∘ t) j (hr.read t ht) hj

theorem catalog (width : m ^ n ≤ w) :
    Catalogued enc (fun x => (sort (books x) (profiles x) width).schema) w :=
  Book.numbered_catalogued (bounds := fun x j => (bound (profiles x j)).trans width)
    h.names (fun r j hr hj => (h.profile r j hr hj).number size)

theorem read_base (width : m ^ n ≤ w) :
    Tape enc (fun x => (sort (books x) (profiles x) width).schema.row)
      (fun x => base (profiles x)) := by
  apply (h.catalog width).row
  intro Y code r j hr hj
  exact (h.profile r j hr hj).number (fun s => (zeroLetter s).val)

theorem read_letter (width : m ^ n ≤ w) {row : ∀ x j,Letter (profiles x j)}
    (input : Tape enc (fun x => (sort (books x) (profiles x) width).schema.row) row)
    {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,I (r y))
    (hr : Computes code (fun y => enc (r y))) (hj : Read code (fun y => books (r y)) j) :
    Tape code (fun y => Tape.number (n := size (profiles (r y) (j y))))
      (fun y => row (r y) (j y)) :=
  ((h.catalog width).read r hr).cell (input.read r hr) hj

theorem read_reset (width : m ^ n ≤ w) {row : ∀ x j,Letter (profiles x j)}
    (input : Tape enc (fun x => (sort (books x) (profiles x) width).schema.row) row)
    (tag : ∀ x,I x → Fin n)
    (choice : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y,I (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => books (r y)) j →
      Tests code (fun y => tag (r y) (j y))) :
    Tape enc (fun x => (sort (books x) (profiles x) width).schema.row)
      (fun x => (reset (profiles x) (tag x)).reset (row x)) := by
  apply (h.catalog width).row
  intro Y code r j hr hj
  have key := (h.profile r j hr hj).map₂ (choice r j hr hj) Prod.mk
  have value := readLookup (fun p : Sizes n m × Fin n => size p.1)
    (fun p => positive p.1) (fun p => clear p.1 p.2)
    (fun y => (profiles (r y) (j y),tag (r y) (j y)))
    (fun y => row (r y) (j y)) key (h.read_letter width input r j hr hj)
  exact value.cong fun y => (cell (profiles (r y)) (tag (r y)) (row (r y)) (j y)).symm

end Reads
end Holant.Oracle.RegisteredReset.Ordinal
