import Holant.MachineRegisterFibreRead
import Holant.PackedFieldData
import Holant.PackedFibreExtraction
import Holant.MachineTerminalSectorRead

/-! Keep the computed register and pure incidence lists, and use the
actual terminal coefficient reader for their solver fibre tables. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart Physical Matrix
open Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x,Field (L x)] [∀ x,Fintype (L x)]
  [∀ x,Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (q : ∀ x,(S x).C → Fin b)


variable {B : ∀ x,Fibre (L x)}
  (wiring : ∀ x,Fibre.SectorWiring (d := Data.extendCoefficients (S := S) f (fun x => algebraMap (S x).K (L x)) x) (B x) (fun e => sectorCoordinate F x e (q x e)))
  (oriented : ∀ x,(wiring x).Oriented)

def terminalFibre (x : X) : Fibre (L x) :=
  (wiring x).extract (oriented x) ((S x).terminalSectorTable (algebraMap (S x).K (L x))
    (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (q x))

omit [Nonempty D] [NeZero b] in
theorem terminalFibre_value (x : X) :
    (terminalFibre F q wiring oriented x).value = (S x).terminalSectorValue (algebraMap (S x).K (L x))
      (fun e => F.U ⟨x,e⟩) (fun e => F.V ⟨x,e⟩) (q x) := by
  symm
  exact (wiring x).extract_value (oriented x) _

abbrev terminalFibreNode (x : X) (i : Fin (B x).reg.v) := (wiring x).vertex i

def terminalFibreLetter (x : X) (i : Fin (B x).reg.v) (z : (B x).Key i)
    (j : (S x).I (terminalFibreNode F q wiring x i)) : Fin (Fintype.card D) :=
  let n := terminalFibreNode F q wiring x i
  let a := (wiring x).coordinates (oriented x) i
  let e := edge (S x).pin n j
  F.padLetter ⟨x,e⟩ (q x e) (a.symm z j)

omit [∀ x, Fintype (L x)] in
theorem InputData.read_sector_query (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y)))
    (v : ∀ y, (S (r y)).W)
    (z : ∀ y i, sectorCoordinate F (r y) (edge (S (r y)).pin (v y) i) (q (r y) (edge (S (r y)).pin (v y) i)))
    (node : Read code (fun y => (S (r y)).nodes) v)
    (letters : Read code (fun y => functions ((S (r y)).pos (v y)) (fun _ => Book.fixed (Fin (Fintype.card D))))
      (fun y i => F.padLetter ⟨r y,edge (S (r y)).pin (v y) i⟩ (q (r y) (edge (S (r y)).pin (v y) i)) (z y i))) :
    (f.pull r).Val code (fun y => (S (r y)).terminalSectorTable (algebraMap (S (r y)).K (L (r y)))
      (fun w => F.U ⟨r y,w⟩) (fun w => F.V ⟨r y,w⟩) (q (r y)) (v y) (z y)) := by
  let a : HeadRequest (S ∘ r) → HeadRequest S := fun z => ⟨r z.1,z.2⟩
  let idx := wireIndex (S ∘ r)
  have queries : Computes (idx.inspect code) (fun w => (wireIndex S).inspect enc (a w)) := by
    apply (wireIndex S).call (a := r ∘ Sigma.fst)
    · exact hr.read Sigma.fst idx.origin
    · exact idx.element
  let pull : SectorFrames (idx.inspect code) ((f.pull r).pull Sigma.fst)
      (fun w : HeadRequest (S ∘ r) => P (a w)) := F.read a queries
  exact @InputData.read_terminal_sector_table Y D inferInstance inferInstance code (S ∘ r) (fun y => L (r y))
    (fun y => inferInstanceAs (Field (L (r y)))) (fun y => inferInstanceAs (Algebra (S (r y)).K (L (r y))))
    (f.pull r) b inferInstance (fun w => P (a w)) pull (h.read r hr) (extension.read r hr)
    (fun y => q (r y)) (sector.read r hr) v node z letters

/-- The incidence reader translates a requested solver key back to the
original vertex's padded coordinate word. Its numerical coefficient is
then read directly from the input and the head frames. -/
theorem InputData.access_terminalFibre
  (incidence : ∀ x,Fibre.SectorWiring (d := Data.extendCoefficients (S := S) f (fun x => algebraMap (S x).K (L x)) x) (B x) (fun e => sectorCoordinate F x e (q x e)))
  (direction : ∀ x,(incidence x).Oriented)
    (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    (layout : Fibre.Access enc f B)
    (names : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (B (r y)).reg.v)
      (z : ∀ y,(B (r y)).Key (i y)),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Oracle.Positions code (fun y => Source.order (B (r y)).reg (i y)) (fun y => (z y).1) →
      Oracle.Positions code (fun y => (B (r y)).leftOrder (i y)) (fun y => (z y).2.1) →
      Oracle.Positions code (fun y => (B (r y)).rightOrder (i y)) (fun y => (z y).2.2) →
      let v (y : Y) := terminalFibreNode F q incidence (r y) (i y)
      Read code (fun y => (S (r y)).nodes) v ∧
      Read code (fun y => functions ((S (r y)).pos (v y)) (fun _ => Book.fixed (Fin (Fintype.card D))))
        (fun y => terminalFibreLetter F q incidence direction (r y) (i y) (z y))) :
    Fibre.Access enc f (terminalFibre F q incidence direction) :=
  ⟨layout.wires,layout.gates,layout.width,layout.arity,layout.endAt,
    layout.length,layout.spins,layout.pairs,layout.source,layout.target,by
      intro Y code r i key hr hi h₀ h₁ h₂
      let assignment (y : Y) := ((incidence (r y)).coordinates (direction (r y)) (i y)).symm (key y)
      obtain ⟨node,letters⟩ := names r i key hr hi h₀ h₁ h₂
      exact h.read_sector_query F q extension sector r hr
        (fun y => terminalFibreNode F q incidence (r y) (i y)) assignment node letters⟩

end Holant.Channel.Filtration.Data
