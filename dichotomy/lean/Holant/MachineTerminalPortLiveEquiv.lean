import Holant.MachineTerminalPortJointWord
import Holant.MachineTerminalPortNativeProbe

/-! Padded coefficient enumeration and native joint-word enumeration
have the same nonzero test whenever the latter covers every carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Chart Oracle.Chart.Weyl Pauli.Change
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {B : I → Type} [∀ i,Fintype (B i)] [∀ i,Nonempty (B i)]
  {enc : X → Word} {S : X → Data D} {L : X → Type} [∀ x,Field (L x)]
  [∀ x,Algebra (S x).K (L x)] {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (sector : ∀ x,(S x).I (v x) → Fin b)

def terminalPortSectorValue (x : X) (digits : (S x).I (v x) → Fin (Fintype.card D)) : L x :=
  ∑ t : (S x).I (v x) → D,
    (∏ i,if dual (S x).pin (v x) i then
      F.paddedU (portHead v x i) (sector x i) (t i) (digits i)
    else F.paddedV (portHead v x i) (sector x i) (digits i) (t i)) *
      algebraMap (S x).K (L x) ((S x).table (v x) t)

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorValue_zero_padding (x : X) (digits : (S x).I (v x) → Fin (Fintype.card D))
    (i : (S x).I (v x))
    (outside : (F.size (portHead v x i) (sector x i)).val ≤ (digits i).val) :
    terminalPortSectorValue F v sector x digits = 0 := by
  unfold terminalPortSectorValue
  apply Finset.sum_eq_zero
  intro t ht
  have zero : (∏ j,if dual (S x).pin (v x) j then
      F.paddedU (portHead v x j) (sector x j) (t j) (digits j)
    else F.paddedV (portHead v x j) (sector x j) (digits j) (t j)) = (0 : L x) := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have notInside : ¬(digits i).val < (F.size (portHead v x i) (sector x i)).val := Nat.not_lt.mpr outside
    by_cases p : dual (S x).pin (v x) i = true <;>
      simp [p,SectorFrames.paddedU,SectorFrames.paddedV,notInside] <;> rfl
  rw [zero,zero_mul]

omit [Nonempty D] [NeZero b] in
theorem terminalPortSectorValue_live_carriers (x : X)
    (digits : (S x).I (v x) → Fin (Fintype.card D))
    (live : terminalPortSectorValue F v sector x digits ≠ 0) :
    ∃ a : ∀ i,SectorCarrier (F.size (portHead v x i) (sector x i)),
      ∀ i,F.padLetter (portHead v x i) (sector x i) (a i) = digits i := by
  have inside (i : (S x).I (v x)) : (digits i).val < (F.size (portHead v x i) (sector x i)).val := by
    by_contra outside
    exact live (terminalPortSectorValue_zero_padding F v sector x digits i (Nat.le_of_not_gt outside))
  refine ⟨fun i => (⟨(digits i).val,inside i⟩,()),?_⟩
  intro i
  apply Fin.ext
  rfl

omit [∀ i,Nonempty (B i)] [Nonempty D] [NeZero b] in
theorem terminalPortSectorValue_live_iff
    (word : ∀ x,Config B → (S x).I (v x) → Fin (Fintype.card D))
    (complete : ∀ x (a : ∀ i,SectorCarrier (F.size (portHead v x i) (sector x i))),
      ∃ z : Config B,∀ i,word x z i = F.padLetter (portHead v x i) (sector x i) (a i))
    (x : X) :
    (∃ digits,terminalPortSectorValue F v sector x digits ≠ 0) ↔
      terminalPortNativeKet F v sector word x ≠ 0 := by
  constructor
  · rintro ⟨digits,live⟩ dead
    obtain ⟨a,ha⟩ := terminalPortSectorValue_live_carriers F v sector x digits live
    obtain ⟨z,hz⟩ := complete x a
    have same : word x z = digits := funext fun i => (hz i).trans (ha i)
    apply live
    have eq := congrFun dead z
    change terminalPortSectorValue F v sector x (word x z) = 0 at eq
    rwa [same] at eq
  · intro live
    have existsLive : ∃ z,terminalPortNativeKet F v sector word x z ≠ 0 := by
      by_contra dead
      apply live
      funext z
      exact not_not.mp (fun h => dead ⟨z,h⟩)
    obtain ⟨z,hz⟩ := existsLive
    exact ⟨word x z,hz⟩

end Holant.Channel.Filtration.Data
