import Holant.ListSubset
import Holant.MachineRingFold

/-! Contractions over listed sets in an input-dependent finite ring. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Book

variable {X : Type} {enc : X → Word} {U K : X → Type}
  {e : Index K} {a : ∀ x, Book (U x)}

def Book.numbering (a : ∀ x, Book (U x)) : Index U :=
  ⟨fun x => (a x).entries.length,fun x => (a x).order⟩

theorem Book.item (h : Listable enc a) {t : ∀ x, U x} :
    (numbering a).Item false (fun _ => True) enc t ↔ Read enc a t :=
  ⟨fun p => (at_slot h _ p).cong (fun _ => Equiv.symm_apply_apply _ _),listed h⟩

namespace Index

abbrev Algebra (e : Index K) [∀ x, CommRing (K x)] (enc : X → Word) :=
  e.RingOps false (fun _ => True) enc
abbrev Val (e : Index K) (enc : X → Word) (t : ∀ x, K x) :=
  e.Item false (fun _ => True) enc t
abbrev names (e : Index K) (x : X) := ofEquiv (e.slot x)

theorem val_iff {z : ∀ x, K x} : e.Val enc z ↔ Read enc e.names z := Iff.rfl

variable [∀ x, CommRing (K x)] [∀ x, Fintype (U x)] {f : ∀ x, U x → K x}
    (h : e.Algebra enc) (k : Listable enc a)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, U (r y)),
      Computes code (fun y => enc (r y)) → Read code (fun y => a (r y)) i →
      (e.pull r).Val code (fun y => f (r y) (i y)))
include h k hf

theorem RingOps.total : e.Val enc (fun x => ∑ i, f x i) := by
  let d := numbering a
  refine h.sum (d := d) k.count ?_
  have p : Computes (d.inspect enc) (fun y => enc y.1) := d.origin
  exact hf Sigma.fst _ p ((Book.item (k.read Sigma.fst p)).mp d.element)

theorem RingOps.timesAll : e.Val enc (fun x => ∏ i, f x i) := by
  let d := numbering a
  refine h.prod (d := d) k.count ?_
  have p : Computes (d.inspect enc) (fun y => enc y.1) := d.origin
  exact hf Sigma.fst _ p ((Book.item (k.read Sigma.fst p)).mp d.element)

end Index
end Holant.Oracle
