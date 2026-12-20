import Holant.MachineFibreGuardedTerminal
import Holant.MachineTerminalChoiceOccupied

/-! The active choice predicate is also the occupancy predicate consumed
by block assembly, including the empty-graph edge case. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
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

private def occupiedData {L : Type} [Field L] (B : Fibre L) :=
  ∀ i : Fin B.reg.v, ∃ z : B.Key i, Pieces.head (B.data i) z ≠ 0

omit [Nonempty D] [NeZero b] in
theorem terminal_filled_occupied_iff (x : X)
    (live : ∀ h : active x,terminalChoiceLive (S := fun x : {x // active x} => S x.val)
      (L := fun x => K x.val) (f := e.pull Subtype.val) (enc := fun x => enc x.val) F choice ⟨x,h⟩)
    (vertex : ¬active x → Nonempty (Fin (P.fibre x).reg.v)) :
    (∀ i : Fin (P.filled (P.terminalCoefficients active F choice wiring oriented) x).reg.v,
      ∃ z : (P.filled (P.terminalCoefficients active F choice wiring oriented) x).Key i,
        Pieces.head ((P.filled (P.terminalCoefficients active F choice wiring oriented) x).data i) z ≠ 0) ↔
      active x := by
  constructor
  · intro occupied
    by_contra dead
    obtain ⟨i⟩ := vertex dead
    obtain ⟨z,hz⟩ := occupied i
    apply hz
    simp [filled,terminalCoefficients,dead,Pieces.head]
  · intro h
    have occupied := terminalFibre_occupied_iff_choiceLive (S := fun x : {x // active x} => S x.val)
      (L := fun x => K x.val) (f := e.pull Subtype.val) (enc := fun x => enc x.val) (B := fun x => P.fibre x.val)
      F choice wiring oriented ⟨x,h⟩
    have eq := congrArg (@occupiedData (K x) _) (P.terminal_filled_active active F choice wiring oriented x h)
    exact Eq.mpr eq (occupied.mpr (live h))

end Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads
