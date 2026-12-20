import Holant.MachineFibrePhysicalPackets

/-! A uniformly padded packet reader supplies the varying slot carriers
of the physical fibre.  The matrices on the common carrier are kept
exactly, so their line names and copy tensor remain unchanged. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Book Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {a w : ℕ}
  {G : ∀ x,PhysicalLayout (S x) a}
  (count : ∀ x,(S x).C × Fin a → ℕ)
  (width : ∀ x i,(G x).regDegree i ≤ w)
  (padded : ∀ x (i : Fin (G x).regBook.entries.length),
    Fin (count x ((G x).registeredPlace i)) → Relay.Label (Fin w) (K x))
  (supported : ∀ x i j, ∃ Q : Relay.Label (Fin ((G x).regDegree i)) (K x),
    Propagation.pack (by simpa using width x i) Q = padded x i j)

/-- Recover the matrix on its actual varying carrier from the exact
uniformly padded matrix. -/
def unpad (x : X) (i : Fin (G x).regBook.entries.length)
    (j : Fin (count x ((G x).registeredPlace i))) :
    Relay.Label (Fin ((G x).regDegree i)) (K x) :=
  Classical.choose (supported x i j)

omit [Fintype D] in
theorem pack_unpad (x : X) (i : Fin (G x).regBook.entries.length)
    (j : Fin (count x ((G x).registeredPlace i))) :
    Propagation.pack (by simpa using width x i) (unpad count width padded supported x i j) =
      padded x i j := Classical.choose_spec (supported x i j)

/-- A bounded numerical search may work entirely with fixed-width
matrices, while its output is consumed by the physical fibre. -/
def of_padded
    (readCount : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (p : ∀ y,(S (r y)).C × Fin a),
      Computes code (fun y => enc (r y)) →
      Read code (fun y => (S (r y)).wires.prod (Book.fin a)) p →
      Counts code (fun y => count (r y) (p y)))
    (readPadded : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (i : ∀ y,Fin (G (r y)).regBook.entries.length)
      (j : ∀ y,Fin (count (r y) ((G (r y)).registeredPlace (i y)))),
      Computes code (fun y => enc (r y)) →
      Read code (fun y => (S (r y)).wires.prod (Book.fin a))
        (fun y => (G (r y)).registeredPlace (i y)) →
      Counts code (fun y => (j y).val) →
      MatRead code (e.pull r) (fun y => padded (r y) (i y) (j y))) :
    HeadPacketReads enc e G w where
  count := count
  width := width
  line := unpad count width padded supported
  readCount := readCount
  readLine r i j hr hp hj := by
    have h := readPadded r i j hr hp hj
    intro u v
    exact (h u v).cong fun y => congrFun (congrFun
      (pack_unpad count width padded supported (r y) (i y) (j y)).symm u) v

omit [Fintype D] in
theorem of_padded_pack
    (readCount : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (p : ∀ y,(S (r y)).C × Fin a),
      Computes code (fun y => enc (r y)) →
      Read code (fun y => (S (r y)).wires.prod (Book.fin a)) p →
      Counts code (fun y => count (r y) (p y)))
    (readPadded : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
      (i : ∀ y,Fin (G (r y)).regBook.entries.length)
      (j : ∀ y,Fin (count (r y) ((G (r y)).registeredPlace (i y)))),
      Computes code (fun y => enc (r y)) →
      Read code (fun y => (S (r y)).wires.prod (Book.fin a))
        (fun y => (G (r y)).registeredPlace (i y)) →
      Counts code (fun y => (j y).val) →
      MatRead code (e.pull r) (fun y => padded (r y) (i y) (j y)))
    (x : X) (i : Fin (G x).regBook.entries.length)
    (j : Fin (count x ((G x).registeredPlace i))) :
    Propagation.pack (by simpa using width x i)
      ((of_padded count width padded supported readCount readPadded).line x i j) = padded x i j :=
  pack_unpad count width padded supported x i j

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
