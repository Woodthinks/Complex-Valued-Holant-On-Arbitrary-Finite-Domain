import Holant.MachineArraySlice
import Holant.MachineArrayTest
import Mathlib.Data.List.Nodup

/-!
# Numbering a finite family by listing its distinct records

A list of distinct names gives both directions of a dense numbering.
This permits dependent sums and filtered finite sets as row and
column types of a linear program.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding

structure Book (A : Type) where
  name : A → Word
  inj : Function.Injective name
  entries : List A
  nodup : entries.Nodup
  complete : ∀ a, a ∈ entries

namespace Book
variable {A B : Type}

def order (a : Book A) : A ≃ Fin a.entries.length :=
  (Equiv.ofBijective _ ⟨List.nodup_iff_injective_get.mp a.nodup,
    fun t => List.mem_iff_get.mp (a.complete t)⟩).symm

def ofEquiv {n : ℕ} (e : A ≃ Fin n) : Book A where
  name a := unary (e a).val
  inj := fun _ _ h => e.injective (Fin.ext (unary_eq.mp h))
  entries := List.ofFn e.symm
  nodup := List.nodup_ofFn.mpr e.symm.injective
  complete a := List.mem_ofFn.mpr ⟨e a,e.symm_apply_apply a⟩

def fin (n : ℕ) : Book (Fin n) := ofEquiv (Equiv.refl _)

def fixed (A : Type) [Fintype A] : Book A := ofEquiv (Fintype.equivFin A)

def transport (a : Book A) (e : A ≃ B) : Book B where
  name b := a.name (e.symm b)
  inj := a.inj.comp e.symm.injective
  entries := a.entries.map e
  nodup := a.nodup.map e.injective
  complete b := List.mem_map.mpr ⟨_,a.complete _,e.apply_symm_apply b⟩

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {U : X → Type}
  {a : ∀ x, Book (U x)} {t u : ∀ x, U x}

abbrev Listable (enc : X → Word) {U : X → Type} (a : ∀ x, Book (U x)) :=
  Tape enc (fun x => Tape.array (a x).name) (fun x => (a x).entries)

abbrev Read (enc : X → Word) {U : X → Type} (a : ∀ x, Book (U x)) (t : ∀ x, U x) :=
  Tape enc (fun x => (a x).name) t

theorem listed (h : Listable enc a) (ht : Read enc a t) :
    Counts enc (fun x => ((a x).order (t x)).val) :=
  h.position (f := fun x => (a x).order)
    (fun x => (List.ofFn_get (a x).entries).symm) ht (fun x => (a x).inj)

theorem at_slot (h : Listable enc a) (i : ∀ x, Fin (a x).entries.length)
    (hi : Counts enc (fun x => (i x).val)) :
    Read enc a (fun x => (a x).order.symm (i x)) := h.getIndex hi

theorem eq (ht : Read enc a t) (hu : Read enc a u) : Tests enc (fun x => t x = u x) :=
  ht.eq hu (fun x => (a x).inj)

theorem all (h : Listable enc a) {f : ∀ x, U x → Prop}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) v →
      Tests code (fun y => f (r y) (v y))) :
    Tests enc (fun x => ∀ i, f x i) :=
  (h.forall_mem (f := f) hf).iff fun x =>
    ⟨fun p i => p i ((a x).complete i),fun p i _ => p i⟩

theorem any (h : Listable enc a) {f : ∀ x, U x → Prop}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) v →
      Tests code (fun y => f (r y) (v y))) :
    Tests enc (fun x => ∃ i, f x i) := by
  apply ((all h (f := fun x i => ¬f x i) (fun r v p q => (hf r v p q).not)).not).iff
  intro x
  simp

theorem list_fin {n : X → ℕ} (hn : Counts enc n) : Listable enc (fun x => fin (n x)) :=
  Tape.range hn

theorem list_fixed (A : Type) [Fintype A] (enc : X → Word) :
    Listable enc (fun _ => fixed A) := Builds.const _ _

theorem list_index (e : Index U) (h : e.Clock false (fun _ => True) enc) :
    Listable enc (fun x => ofEquiv (e.slot x)) := by
  apply Tape.ofFn (f := fun x => (e.slot x).symm) h
  exact (Unary.index enc e.length).congr fun y => by simp [ofEquiv]

end Book
end Holant.Oracle
