import Holant.MachineRegisteredPaddedReads
import Holant.ResidueTerminalLineAlphabet

/-! The fixed-width packet search is indexed by the original physical
wire and slot. Its query oracle directly supplies the fibre packet book. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Matrix Oracle Oracle.Book Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {D X : Type} [Fintype D] {enc : X → Word} {S : X → Data D}
  {K : X → Type} [∀ x,Field (K x)] {e : Oracle.Index K} {a w : ℕ}
  {G : ∀ x,PhysicalLayout (S x) a}

def placeIndex : Oracle.Index (fun x => (S x).C × Fin a) :=
  ⟨fun x => ((S x).wires.prod (Book.fin a)).entries.length,
    fun x => ((S x).wires.prod (Book.fin a)).order⟩

abbrev Place := (x : X) × ((S x).C × Fin a)

theorem place_call (data : InputData enc S) {Y : Type} {code : Y → Word}
    (r : Y → X) (p : ∀ y,(S (r y)).C × Fin a)
    (hr : Computes code (fun y => enc (r y)))
    (hp : Read code (fun y => (S (r y)).wires.prod (Book.fin a)) p) :
    Computes code (fun y => (placeIndex (S := S) (a := a)).inspect enc ⟨r y,p y⟩) := by
  apply (placeIndex (S := S) (a := a)).call hr
  exact Book.listed ((Book.list_prod data.wires (Book.list_fin (.const _ a))).read r hr) hp

variable (count : Place (S := S) (a := a) → ℕ)
  (width : ∀ x i,(G x).regDegree i ≤ w)
  (Q : ∀ p : Place (S := S) (a := a),Fin (count p) → Relay.Label (Fin w) (K p.1))
  (supported : ∀ x i j, ∃ M : Relay.Label (Fin ((G x).regDegree i)) (K x),
    Propagation.pack (by simpa using width x i) M = Q ⟨x,(G x).registeredPlace i⟩ j)

/-- Supplying the count and matrix reads once on inspected physical
places yields the ordinary `HeadPacketReads` callbacks. -/
def of_place_query (data : InputData enc S)
    (countRead : Counts ((placeIndex (S := S) (a := a)).inspect enc) count)
    (lineRead : ∀ {Y : Type} {code : Y → Word} (r : Y → Place (S := S) (a := a))
      (i : ∀ y,Fin (count (r y))),
      Computes code (fun y => (placeIndex (S := S) (a := a)).inspect enc (r y)) →
      Counts code (fun y => (i y).val) →
      MatRead code (e.pull (Sigma.fst ∘ r)) (fun y => Q (r y) (i y))) :
    HeadPacketReads enc e G w := by
  apply of_padded (fun x p => count ⟨x,p⟩) width
    (fun x i j => Q ⟨x,(G x).registeredPlace i⟩ j) supported
  · intro Y code r p hr hp
    exact countRead.read (fun y => ⟨r y,p y⟩) (place_call data r p hr hp)
  · intro Y code r i j hr hp hj
    exact lineRead (fun y => ⟨r y,(G (r y)).registeredPlace (i y)⟩) j
      (place_call data r _ hr hp) hj

theorem of_place_query_pack (data : InputData enc S)
    (countRead : Counts ((placeIndex (S := S) (a := a)).inspect enc) count)
    (lineRead : ∀ {Y : Type} {code : Y → Word} (r : Y → Place (S := S) (a := a))
      (i : ∀ y,Fin (count (r y))),
      Computes code (fun y => (placeIndex (S := S) (a := a)).inspect enc (r y)) →
      Counts code (fun y => (i y).val) →
      MatRead code (e.pull (Sigma.fst ∘ r)) (fun y => Q (r y) (i y)))
    (x : X) (i : Fin (G x).regBook.entries.length)
    (j : Fin (count ⟨x,(G x).registeredPlace i⟩)) :
    Propagation.pack (by simpa using width x i)
      ((of_place_query count width Q supported data countRead lineRead).line x i j) =
      Q ⟨x,(G x).registeredPlace i⟩ j := by
  exact pack_unpad (fun x p => count ⟨x,p⟩) width
    (fun x i j => Q ⟨x,(G x).registeredPlace i⟩ j) supported x i j

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
