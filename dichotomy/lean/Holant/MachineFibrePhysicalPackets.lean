import Holant.MachineFibrePhysicalAccess
import Holant.MachineRelayPad
import Holant.MachineMatRead

/-! Address a compact registered wire by its actual physical head and
formal slot. Summing the read line packets gives the solver copy tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Tour Quadratic.Mixed.WeylNetwork
open scoped Classical Kronecker

variable {D : Type} {d : Data D} {a : ℕ} (G : PhysicalLayout d a)

def formalPlace (d : Data D) {a : ℕ} (i : Fin (d.formalSize a)) : d.C × Fin a :=
  (d.formalWire (i,false),d.formalSlot (i,false))

def registeredPlace (i : Fin G.regBook.entries.length) : d.C × Fin a :=
  formalPlace d (G.regBook.order.symm i).val

def purePlace (i : Fin G.pureBook.entries.length) : d.C × Fin a :=
  formalPlace d (G.pureBook.order.symm i).val

def formalPlaceEquiv (d : Data D) (a : ℕ) : Fin (d.formalSize a) ≃ d.C × Fin a :=
  finProdFinEquiv.symm.trans (d.wires.order.symm.prodCongr (Equiv.refl _))

theorem formalPlaceEquiv_apply (i : Fin (d.formalSize a)) : formalPlaceEquiv d a i = formalPlace d i := rfl

variable [Fintype D] {X : Type} {enc : X → Word} {S : X → Data D} {K : X → Type}
  [∀ x,Field (K x)] {e : Oracle.Index K} {Gx : ∀ x,PhysicalLayout (S x) a}

namespace Reads

theorem formalPlaceRead (h : Reads enc Gx) {Y : Type} {code : Y → Word} (r : Y → X)
    (i : ∀ y,Fin ((S (r y)).formalSize a)) (hr : Computes code (fun y => enc (r y)))
    (hi : Counts code (fun y => (i y).val)) :
    Read code (fun y => (S (r y)).wires.prod (Book.fin a)) (fun y => formalPlace (S (r y)) (i y)) := by
  have edge := Book.at_slot (h.input.wires.read r hr) (fun y => (finProdFinEquiv.symm (i y)).1)
    (hi.div (.const _ a))
  have slot : Tape code (fun _ => Tape.number) (fun y => (finProdFinEquiv.symm (i y)).2) := hi.mod (.const _ a)
  exact Book.pair edge slot

theorem registeredPlaceRead (h : Reads enc Gx) {Y : Type} {code : Y → Word} (r : Y → X)
    (i : ∀ y,Fin (Gx (r y)).regBook.entries.length) (hr : Computes code (fun y => enc (r y)))
    (hi : Counts code (fun y => (i y).val)) :
    Read code (fun y => (S (r y)).wires.prod (Book.fin a))
      (fun y => (Gx (r y)).registeredPlace (i y)) :=
  h.formalPlaceRead r _ hr (Book.at_slot (h.registers.read r hr) i hi).finite

end Reads

/-- Numerical line entries are indexed by the same physical slot and line
number as the terminal `V` alphabet. -/
structure HeadPacketReads (enc : X → Word) (e : Oracle.Index K) (Gx : ∀ x,PhysicalLayout (S x) a) (w : ℕ) where
  count : ∀ x,(S x).C × Fin a → ℕ
  width : ∀ x i,(Gx x).regDegree i ≤ w
  line : ∀ x (i : Fin (Gx x).regBook.entries.length),
    Fin (count x ((Gx x).registeredPlace i)) → Relay.Label (Fin ((Gx x).regDegree i)) (K x)
  readCount : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (p : ∀ y,(S (r y)).C × Fin a),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires.prod (Book.fin a)) p →
    Counts code (fun y => count (r y) (p y))
  readLine : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin (Gx (r y)).regBook.entries.length)
    (j : ∀ y,Fin (count (r y) ((Gx (r y)).registeredPlace (i y)))),
    Computes code (fun y => enc (r y)) → Read code (fun y => (S (r y)).wires.prod (Book.fin a))
      (fun y => (Gx (r y)).registeredPlace (i y)) → Counts code (fun y => (j y).val) →
    MatRead code (e.pull r) (fun y => Propagation.pack (by simpa using width (r y) (i y)) (line (r y) (i y) (j y)))

namespace HeadPacketReads

variable {w : ℕ} (P : HeadPacketReads enc e Gx w)

def fibre (x : X) : Fibre (K x) :=
  (Gx x).skeleton (K x) (fun i => Fin (P.count x ((Gx x).registeredPlace i))) (P.line x)

theorem access (h : Reads enc Gx) (ops : e.RingOps false (fun _ => True) enc) : Fibre.Access enc e P.fibre :=
  h.access P.line ops

theorem observed (h : Reads enc Gx) (ops : e.RingOps false (fun _ => True) enc) :
    Source.Observed enc e (fun x => (P.fibre x).reg) := by
  let Z := Source.Wire (fun x => (P.fibre x).reg)
  let code := (Source.wireIndex (fun x => (P.fibre x).reg)).inspect enc
  let base : Z → X := Sigma.fst
  have fromWire : Computes code (fun z => enc (base z)) := (Source.wireIndex _).origin
  let places : ∀ z : Z, (S z.1).C × Fin a := fun z => (Gx z.1).registeredPlace z.2
  have place := h.registeredPlaceRead base Sigma.snd fromWire (Source.wireIndex _).element
  apply Propagation.copies (d := w) (Q := fun z : Z => (P.fibre z.1).reg.Q z.2)
    (fun z => (Fintype.card_fin _).le.trans (P.width z.1 z.2))
  intro l r
  have counts := P.readCount base places fromWire place
  let M (z : Z) (i : Fin (P.count z.1 (places z))) : Relay.Label (Fin w) (K z.1) :=
    Propagation.pack (by simpa using P.width z.1 z.2) (P.line z.1 z.2 i)
  have v : (e.pull base).Val code (fun z => ∑ i, M z i l.1 r.1 * M z i l.2 r.2) := by
    apply (ops.read base fromWire).sumFin counts
    intro Y src t i ht hi
    have pull := fromWire.read t ht
    have pkt := P.readLine (base ∘ t) (fun y => (t y).2) i pull (place.read t ht) hi
    exact (ops.read (base ∘ t) pull).mul (pkt l.1 r.1) (pkt l.2 r.2)
  exact v.cong fun _ => by simp only [Cut.copy,Matrix.sum_apply,Matrix.kroneckerMap_apply,M,Function.comp_apply,fibre,skeleton]; rfl

end HeadPacketReads
end Holant.Channel.Filtration.Data.PhysicalLayout
