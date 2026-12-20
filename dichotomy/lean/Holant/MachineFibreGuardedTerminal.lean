import Holant.MachineFibreGuardedData
import Holant.PackedTerminalFibreRead

/-! Fill the active branch by the extracted terminal fibre and fill the
remaining choices with zero, while keeping one readable solver skeleton. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
open Oracle Oracle.Chart Quadratic.Mixed.WeylNetwork Rigid
open scoped Classical
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D} {a w b : ℕ}
  [NeZero b] {K : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Algebra (S x).K (K x)] {e : Oracle.Index K} {G : ∀ x,PhysicalLayout (S x) a}
  (P : HeadPacketReads enc e G w) (active : X → Prop)

variable {projector : ∀ q : HeadRequest (fun x : {x // active x} => S x.val),
    Fin b → Matrix D D (K q.1.val)}
  (F : SectorFrames ((wireIndex (fun x : {x // active x} => S x.val)).inspect (fun x => enc x.val))
    ((e.pull (Subtype.val : {x // active x} → X)).pull Sigma.fst) projector)
  (choice : ∀ x : {x // active x},(S x.val).C → Fin b)
  (wiring : ∀ x : {x // active x},Fibre.SectorWiring
    (d := Data.extendCoefficients (S := fun x : {x // active x} => S x.val)
      (e.pull Subtype.val) (fun x => algebraMap (S x.val).K (K x.val)) x)
    (P.fibre x.val) (fun c => SectorCarrier (F.size ⟨x,c⟩ (choice x c))))
  (oriented : ∀ x,(wiring x).Oriented)

def terminalCoefficients : P.Coefficients := fun x i z =>
  if h : active x then
    let q : {x // active x} := ⟨x,h⟩
    (terminalFibre (S := fun x : {x // active x} => S x.val)
      (f := e.pull Subtype.val) (B := fun x => P.fibre x.val) F choice wiring oriented q).data
        i z.1 z.2.1 z.2.2
  else 0

omit [Nonempty D] [NeZero b] in
theorem terminal_coefficients_read (ops : e.RingOps false (fun _ => True) enc)
    (test : Tests enc active)
    (access : Fibre.Access (fun x : {x // active x} => enc x.val) (e.pull Subtype.val)
      (terminalFibre (S := fun x : {x // active x} => S x.val)
        (f := e.pull Subtype.val) (B := fun x => P.fibre x.val) F choice wiring oriented)) :
    P.ReadCoefficients (P.terminalCoefficients active F choice wiring oriented) := by
  intro Y code t i z ht hi hr hu hv
  apply Builds.cases (fun y => active (t y)) (test.read t ht)
  · let r (y : {y // active (t y)}) : {x // active x} := ⟨t y.val,y.property⟩
    have read := access.data r (fun y => i y.val) (fun y => z y.val)
      (ht.read Subtype.val (.identity _)) (hi.read Subtype.val (.identity _))
      (hr.read Subtype.val (.identity _)) (hu.read Subtype.val (.identity _))
      (hv.read Subtype.val (.identity _))
    exact read.cong (fun y => by simp [terminalCoefficients,y.property,r,Pieces.head])
  · exact ((ops.read (t ∘ Subtype.val) (ht.read Subtype.val (.identity _))).zero).cong
      (fun y => by simp [terminalCoefficients,y.property])

omit [Nonempty D] [NeZero b] in
theorem terminal_filled_active (x : X) (h : active x) :
    P.filled (P.terminalCoefficients active F choice wiring oriented) x =
      terminalFibre (S := fun x : {x // active x} => S x.val)
        (f := e.pull Subtype.val) (B := fun x => P.fibre x.val) F choice wiring oriented ⟨x,h⟩ := by
  simp only [filled,terminalCoefficients,terminalFibre,Fibre.SectorWiring.extract,dite_eq_left h]
  congr 1

omit [Nonempty D] [NeZero b] in
theorem terminal_filled_active_value (x : X) (h : active x) :
    (P.filled (P.terminalCoefficients active F choice wiring oriented) x).value =
      (S x).terminalSectorValue (algebraMap (S x).K (K x))
        (fun c => F.U ⟨⟨x,h⟩,c⟩) (fun c => F.V ⟨⟨x,h⟩,c⟩) (choice ⟨x,h⟩) := by
  rw [P.terminal_filled_active active F choice wiring oriented x h]
  have value := terminalFibre_value (S := fun x : {x // active x} => S x.val)
    (f := e.pull Subtype.val) (B := fun x => P.fibre x.val) F choice wiring oriented ⟨x,h⟩
  exact value

omit [Nonempty D] [NeZero b] in
theorem terminal_filled_dead_value (x : X) (dead : ¬active x)
    (v : Fin (P.fibre x).reg.v) :
    (P.filled (P.terminalCoefficients active F choice wiring oriented) x).value = 0 := by
  apply Fibre.value_zero_of_gate_zero (P.filled (P.terminalCoefficients active F choice wiring oriented) x) v
  funext r u z
  simp [filled,terminalCoefficients,dead]

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
