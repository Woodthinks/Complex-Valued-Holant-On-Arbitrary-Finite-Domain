import Holant.MachineTerminalPortLiveEquiv
import Holant.MachineTerminalPortGauge

/-! The padded visit test is the nonzero test of the unpadded tensor
in the same independently selected incidence frames. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Chart Oracle.Chart.Weyl
open scoped Classical

variable {X D : Type} [Fintype D] [Nonempty D]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x,Field (L x)]
  [∀ x,Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (sector : ∀ x,(S x).I (v x) → Fin b)

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorValue_pad (x : X)
    (a : ∀ i,SectorCarrier (F.size (portHead v x i) (sector x i))) :
    terminalPortSectorValue F v sector x
      (fun i => F.padLetter (portHead v x i) (sector x i) (a i)) =
    portCompress (fun i => dual (S x).pin (v x) i)
      (fun i => F.U (portHead v x i) (sector x i))
      (fun i => F.V (portHead v x i) (sector x i))
      (fun t => algebraMap (S x).K (L x) ((S x).table (v x) t)) a := by
  simp only [terminalPortSectorValue,portCompress,Matrix.mulVec,dotProduct,kron,portWrite]
  apply Finset.sum_congr rfl
  intro t ht
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : dual (S x).pin (v x) i = true <;>
    simp [h,SectorFrames.paddedU_entry,SectorFrames.paddedV_entry] <;> rfl

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorValue_live_iff_compress (x : X) :
    (∃ digits,terminalPortSectorValue F v sector x digits ≠ 0) ↔
      portCompress (fun i => dual (S x).pin (v x) i)
        (fun i => F.U (portHead v x i) (sector x i))
        (fun i => F.V (portHead v x i) (sector x i))
        (fun t => algebraMap (S x).K (L x) ((S x).table (v x) t)) ≠ 0 := by
  constructor
  · rintro ⟨digits,live⟩ zero
    obtain ⟨a,ha⟩ := terminalPortSectorValue_live_carriers F v sector x digits live
    apply live
    have equal : (fun i => F.padLetter (portHead v x i) (sector x i) (a i)) = digits := funext ha
    rw [← equal,terminalPortSectorValue_pad,zero]
    rfl
  · intro live
    obtain ⟨a,ha⟩ : ∃ a,portCompress (fun i => dual (S x).pin (v x) i)
        (fun i => F.U (portHead v x i) (sector x i))
        (fun i => F.V (portHead v x i) (sector x i))
        (fun t => algebraMap (S x).K (L x) ((S x).table (v x) t)) a ≠ 0 := by
      by_contra h
      apply live
      funext a
      exact not_not.mp (fun z => h ⟨a,z⟩)
    exact ⟨fun i => F.padLetter (portHead v x i) (sector x i) (a i),by
      rw [terminalPortSectorValue_pad]
      exact ha⟩

end Holant.Channel.Filtration.Data
