import Holant.MachineTransitionPanel
import Holant.MachineRouteRegroupedSupport
import Holant.ListBook

/-! The registered and prefix alphabets have dense ordinal names.
The registered catalogue uses its actual line counts, and the base
row uses the first name from each nonempty alphabet. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Book

open Routing ClassicalSum
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {w : ℕ}
  (book : Book I) (size : I → ℕ) (bound : ∀ i, size i ≤ w)

def numberedSort : Sorted (Routing.Alphabet w) where
  I := I
  finite := inferInstance
  eq := inferInstance
  sort i := ⟨size i,Nat.lt_succ_of_le (bound i)⟩
  L := {
    indices := book.entries
    values i := List.finRange (size i)
    complete := book.complete
    full := fun _ _ => by simp }
  name := book.name
  letter _ := Tape.number
  unique := book.inj
  distinct _ := Tape.number_unique

def numberedBase (live : ∀ i, 0 < size i) : Tuple (Routing.Alphabet w) (book.numberedSort size bound).sort :=
  fun i => ⟨0,live i⟩

variable {X : Type} {enc : X → Word} {I' : X → Type} [∀ x,Fintype (I' x)] [∀ x,DecidableEq (I' x)]
  {books : ∀ x,Book (I' x)} {sizes : ∀ x,I' x → ℕ} {bounds : ∀ x i,sizes x i ≤ w}
  (names : Listable enc books)
  (counts : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,I' (r y)),
    Computes code (fun y => enc (r y)) → Read code (fun y => books (r y)) i →
    Counts code (fun y => sizes (r y) (i y)))

include names counts in
theorem numbered_catalogued : Catalogued enc (fun x => ((books x).numberedSort (sizes x) (bounds x)).schema) w where
  narrow x := by
    intro i
    constructor
    · change (List.finRange (sizes x i)).length ≤ w
      simpa using bounds x i
    · intro z
      simpa only [numberedSort,Sorted.schema,Tape.number,Encoding.unary,List.length_replicate] using
        z.isLt.le.trans (bounds x i)
  indices := names
  values r i hr hi := Tape.range (counts r i hr hi)

include names counts in
theorem numbered_base (live : ∀ x i, 0 < sizes x i) :
    Tape enc (fun x => ((books x).numberedSort (sizes x) (bounds x)).schema.row)
      (fun x => (books x).numberedBase (sizes x) (bounds x) (live x)) := by
  apply (numbered_catalogued (bounds := bounds) names counts).row
  intro Y code r i hr hi
  exact Builds.const _ []

end Holant.Oracle.Book

namespace Holant.Oracle.Transfer

open Tour Routing ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K}
  [∀ x, Field (K x)] [∀ x, DecidableEq (K x)]
  {n : X → ℕ} {b d w m : ℕ} {A B : X → Sorted (Routing.Alphabet w)}
  {G : ∀ x, Guide (n x) b} {T : ∀ x, Site (A x) (n x) b d (K x)}

theorem Prepared.presented_regrouped (h : Prepared enc e A B G T m)
    (ops : e.RingOps false (fun _ => True) enc) (π : Equiv.Perm (Fin d × Fin d))
    (limited : ∀ x,(T x).Limited (G x) w) :
    Presented enc (fun x => (T x).panelRegrouped (B x) (G x) π (limited x)) m where
  inputs := h.inputs
  lines := h.lines
  routes := by
    apply h.guided.tests
      (T := fun x p => ((T x).data p).schedule.withTerminal (terminalRegrouped π))
    intro Y code r p hr hp proper permits
    exact ((h.tables.read r hr).source hp).compile_regrouped (ops.read r hr) π
      (fun y => limited (r y) (p y) (proper y) (permits y))
  small x := (T x).small (G x) (h.short x)
  scope r _ hr hq := (h.read r hr).scope hq

end Holant.Oracle.Transfer

namespace Holant.Oracle.Routing.Presented

open ClassicalSum
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {X : Type} {enc : X → Word} {w m : ℕ} {P : X → Panel w}
  (h : Presented enc P m)
  {a : ∀ x,(P x).choice} {b : ∀ x,(P x).wire}

def baseRow (live : ∀ x,(P x).batch.inhabited) (x : X) : (P x).row :=
  Layout.labels (a x) (b x) ((P x).batch.emptyRow (P x).narrow (live x))

include h in
theorem baseRow_read (ha : Tape enc (fun x => (P x).U.schema.row) a)
    (hb : Tape enc (fun x => (P x).V.schema.row) b) (live : ∀ x,(P x).batch.inhabited) :
    Tape enc (fun x => (P x).S.row) (baseRow (a:=a) (b:=b) live) := by
  have extra : Tape enc (fun x => (P x).W.schema.row)
      (fun x => (P x).batch.emptyRow (P x).narrow (live x)) := h.routes.defaultRow live
  exact h.physical.sortedPair (h.wires.sortedSum h.extra) ha (h.wires.sortedPair h.extra hb extra)

end Holant.Oracle.Routing.Presented
