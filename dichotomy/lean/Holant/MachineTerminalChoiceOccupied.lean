import Holant.MachineTerminalChoiceLive
import Holant.PackedTerminalFibreRead
import Holant.PackedFibreOccupied

/-! The executable padded-row test is exactly local occupancy of the
solver fibre obtained by the physical incidence reindexing. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D] {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x,Field (L x)] [∀ x,Fintype (L x)] [∀ x,Algebra (S x).K (L x)]
  {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (choice : ∀ x,(S x).C → Fin b)

omit [Nonempty D] [(x : X) → Fintype (L x)] [NeZero b] in
theorem terminalChoiceVertexValue_live_carriers (x : X) (node : (S x).W)
    (digits : (S x).I node → Fin (Fintype.card D))
    (live : terminalChoiceVertexValue F choice x node digits ≠ 0) :
    ∃ a : ∀ i,sectorCoordinate F x (edge (S x).pin node i) (choice x (edge (S x).pin node i)),
      ∀ i,F.padLetter ⟨x,edge (S x).pin node i⟩ (choice x (edge (S x).pin node i)) (a i) = digits i := by
  have inside (i : (S x).I node) : (digits i).val <
      (F.size ⟨x,edge (S x).pin node i⟩ (choice x (edge (S x).pin node i))).val := by
    by_contra outside
    apply live
    unfold terminalChoiceVertexValue
    apply Finset.sum_eq_zero
    intro t ht
    have factor : (∏ j,if dual (S x).pin node j then
        F.paddedU ⟨x,edge (S x).pin node j⟩ (choice x (edge (S x).pin node j)) (t j) (digits j)
      else F.paddedV ⟨x,edge (S x).pin node j⟩ (choice x (edge (S x).pin node j)) (digits j) (t j)) = (0 : L x) := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      split <;> simp [SectorFrames.paddedU,SectorFrames.paddedV,outside]
    rw [factor,zero_mul]
  refine ⟨fun i => (⟨(digits i).val,inside i⟩,()),?_⟩
  intro i
  apply Fin.ext
  rfl

omit [Nonempty D] [(x : X) → Fintype (L x)] [NeZero b] in
theorem terminalChoiceLive_iff_sectorTables (x : X) :
    terminalChoiceLive F choice x ↔
      ∀ node,(S x).terminalSectorTable (algebraMap (S x).K (L x))
        (fun c => F.U ⟨x,c⟩) (fun c => F.V ⟨x,c⟩) (choice x) node ≠ 0 := by
  constructor
  · intro live node dead
    obtain ⟨digits,hd⟩ := live node
    obtain ⟨a,ha⟩ := terminalChoiceVertexValue_live_carriers F choice x node digits hd
    apply hd
    have same : (fun i => F.padLetter ⟨x,edge (S x).pin node i⟩
        (choice x (edge (S x).pin node i)) (a i)) = digits := funext ha
    rw [← same,terminalChoiceValue_on_carriers]
    rw [dead]
    rfl
  · intro live node
    have entry : ∃ a,(S x).terminalSectorTable (algebraMap (S x).K (L x))
        (fun c => F.U ⟨x,c⟩) (fun c => F.V ⟨x,c⟩) (choice x) node a ≠ 0 := by
      by_contra no
      apply live node
      funext a
      exact not_not.mp (fun h => no ⟨a,h⟩)
    obtain ⟨a,ha⟩ := entry
    refine ⟨fun i => F.padLetter ⟨x,edge (S x).pin node i⟩
      (choice x (edge (S x).pin node i)) (a i),?_⟩
    rwa [terminalChoiceValue_on_carriers]

variable {B : ∀ x,Fibre (L x)}
  (wiring : ∀ x,Fibre.SectorWiring (d := Data.extendCoefficients (S := S) f
    (fun x => algebraMap (S x).K (L x)) x) (B x)
    (fun c => sectorCoordinate F x c (choice x c)))
  (oriented : ∀ x,(wiring x).Oriented)

omit [Nonempty D] [NeZero b] in
theorem terminalFibre_occupied_iff_choiceLive (x : X) :
    (∀ i : Fin (terminalFibre F choice wiring oriented x).reg.v,
      ∃ z : (terminalFibre F choice wiring oriented x).Key i,
        Rigid.Pieces.head ((terminalFibre F choice wiring oriented x).data i) z ≠ 0) ↔
      terminalChoiceLive F choice x := by
  rw [terminalChoiceLive_iff_sectorTables]
  exact (wiring x).extract_occupied_iff (oriented x) _

end Holant.Channel.Filtration.Data
