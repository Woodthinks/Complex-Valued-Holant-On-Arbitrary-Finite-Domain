import Holant.ClassicalUniformPrefixProduction
import Holant.ClassicalUniformCenterMixedCopy
import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformCenterGuardedRPR

/-! The fixed prefix fold permits branches with no projective packet.
Their two formal fold states coincide with the scalar slot center. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Slot.Hilbert History Change
open scoped Classical MatrixOrder ComplexOrder

variable {I C D X : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype X] [DecidableEq X]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (h : History S)
  {A B G : h.J → Type}
  [∀ z,Fintype (A z)] [∀ z,DecidableEq (A z)] [∀ z,Nonempty (A z)]
  [∀ z,Fintype (B z)] [∀ z,DecidableEq (B z)] [∀ z,Nonempty (B z)]
  [∀ z,Fintype (G z)] [∀ z,AddCommGroup (G z)] [∀ z,DecidableEq (G z)]
  (U : ∀ z,Matrix X (A z × B z) ℂ) (complete : h.J → Bool)
  (T : ∀ z,complete z = true → Projective (A z) (G z))

def mixedPrefixScalar (z : h.J) := scalarSlotCenter (U z)

def mixedPrefixComplete (z : h.J) : Op ((X × X) × (X × X)) :=
  if he : complete z = true then ∑ i,outer (packetLine (U z) (T z he) i)
  else scalarSlotCenter (U z)

omit [DecidableEq D] [Nonempty D] [(z : h.J) → DecidableEq (G z)] in
theorem mixedPrefix_product (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (z : h.J) (a b : Bool) :
    productRange (if a then mixedPrefixComplete h U complete T z else mixedPrefixScalar h U z)
      (if b then mixedPrefixComplete h U complete T z else mixedPrefixScalar h U z) =
      if a || b then mixedPrefixComplete h U complete T z else mixedPrefixScalar h U z := by
  by_cases he : complete z = true
  · have scalar : mixedPrefixScalar h U z =
        cornerState (packetLine (U z) (T z he)) (Fintype.card (G z) : ℂ)⁻¹ false := by
      rw [packet_center_scalar (U z) (T z he) (isometry z)]
      simp [mixedPrefixScalar,scalarSlotCenter,Fintype.card_prod,pow_two]
    have full : mixedPrefixComplete h U complete T z =
        cornerState (packetLine (U z) (T z he)) (Fintype.card (G z) : ℂ)⁻¹ true := by
      simp [mixedPrefixComplete,he,cornerState]
    rw [scalar,full]
    have read (r : Bool) :
        (if r then cornerState (packetLine (U z) (T z he)) (Fintype.card (G z) : ℂ)⁻¹ true
         else cornerState (packetLine (U z) (T z he)) (Fintype.card (G z) : ℂ)⁻¹ false) =
          cornerState (packetLine (U z) (T z he)) (Fintype.card (G z) : ℂ)⁻¹ r := by
      cases r <;> rfl
    rw [read,read,read]
    exact packet_center_product (U z) (T z he) (isometry z) a b
  · have same : mixedPrefixComplete h U complete T z = mixedPrefixScalar h U z := dite_eq_right he
    rw [same,ite_self,ite_self,ite_self]
    exact scalarSlotCenter_product (U z) (isometry z)

variable (physical : Physical S) (P : Placement C D X)

include physical in
omit [(z : h.J) → DecidableEq (G z)] in
theorem controls_ordered_mixed_prefix (R : h.J → Ranks I) (j : I)
    (s : Finset I) (xs : List I) (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset I → I → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (shape : ∀ s i z,center (M s i z) (positive s i z) =
      branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (mixedPrefixScalar h U)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs))) := by
  apply controls_prefix_branchChoices h physical P (mixedPrefixScalar h U)
    (mixedPrefixComplete h U complete T) (mixedPrefix_product h U complete T isometry)
    (fun _ => false) (orderedPrefixFlags h R j s xs)
  · exact start
  · refine orderedPrefixFlags_available h R j s xs (P := fun flag =>
      h.Controls (Physical.matrices (Physical.matrices P))
        (branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flag)) ?_
    intro t i
    have gate := History.controls_uniform_center_on_matrix physical h P (M t i)
      (positive t i) (available t i)
    have eq : (fun z => center (M t i z) (positive t i z)) =
        branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
          (rankPrefixFlag h R j i t) := funext (shape t i)
    rw [eq] at gate
    exact gate

include physical in
omit [(z : h.J) → DecidableEq (G z)] in
/-- The same ordered fold with slot-guarded RPR operations. -/
theorem controls_ordered_guarded_prefix (R : h.J → Ranks I) (j : I)
    (s : Finset I) (xs : List I) (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset I → I → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (sectorGate : h.Controls (Physical.matrices P) (fun z => space (U z)))
    (sameSupport : ∀ s i z,
      powerAt (oneSidedGuardGram_positive (space (U z)) (M s i z)) 0 =
        guardedRangeSupport (space (U z)) (M s i z))
    (shape : ∀ s i z,guardedCenter (space (U z)) (M s i z) (positive s i z) =
      branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (mixedPrefixScalar h U)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs))) := by
  apply controls_prefix_branchChoices h physical P (mixedPrefixScalar h U)
    (mixedPrefixComplete h U complete T) (mixedPrefix_product h U complete T isometry)
    (fun _ => false) (orderedPrefixFlags h R j s xs)
  · exact start
  · refine orderedPrefixFlags_available h R j s xs (P := fun flag =>
      h.Controls (Physical.matrices (Physical.matrices P))
        (branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flag)) ?_
    intro t i
    have gate := History.controls_guarded_center_of_support physical h P (M t i) (fun z => space (U z))
      (positive t i) (available t i) sectorGate
      (fun z => (space_positive (U z)).isHermitian.eq) (sameSupport t i)
    have eq : (fun z => guardedCenter (space (U z)) (M t i z) (positive t i z)) =
        branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
          (rankPrefixFlag h R j i t) := funext (shape t i)
    rw [eq] at gate
    exact gate

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [∀ (z : h.J), Nonempty (A z)] [∀ (z : h.J), Nonempty (B z)] [(z : h.J) → DecidableEq (G z)] in
/-- Once all branches that need a packet have encountered their fixed
change, the folded matrix has the shape used by the mixed copy gate. -/
theorem mixedPrefix_final_shape (flags : h.J → Bool)
    (completeSeen : ∀ z,complete z = true → flags z = true) (z : h.J) :
    branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flags z =
      mixedCenter (U z) (Fintype.card (A z × A z) : ℂ)⁻¹ (complete z) (T z) := by
  have read (b : Bool) (L : b = true → Projective (A z) (G z)) (seen : b = true → flags z = true) :
      (if flags z then
        (if hb : b = true then ∑ i,outer (packetLine (U z) (L hb) i) else scalarSlotCenter (U z))
       else scalarSlotCenter (U z)) =
        mixedCenter (U z) (Fintype.card (A z × A z) : ℂ)⁻¹ b L := by
    cases b with
    | false => cases flags z <;> rfl
    | true => rw [seen rfl]; rfl
  exact read (complete z) (T z) (completeSeen z)

omit [DecidableEq D] [Nonempty D] [DecidableEq X] [∀ (z : h.J), Nonempty (A z)] [∀ (z : h.J), Nonempty (B z)] [(z : h.J) → DecidableEq (G z)] in
theorem mixedPrefix_positive (flags : h.J → Bool) (z : h.J) :
    (branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flags z).PosSemidef := by
  by_cases flag : flags z = true
  · by_cases he : complete z = true
    · simp only [branchChoice,flag,ite_true,mixedPrefixComplete,he,dite_eq_left]
      exact Matrix.posSemidef_sum _ (fun i _ => Matrix.posSemidef_vecMulVec_self_star _)
    · simpa [branchChoice,flag,mixedPrefixComplete,he,mixedPrefixScalar] using
        scalarSlotCenter_positive (U z)
  · simpa [branchChoice,flag,mixedPrefixScalar] using scalarSlotCenter_positive (U z)

include physical in
omit [(z : h.J) → DecidableEq (G z)] in
/-- The fixed prefix fold and the proper-block weave produce the
complete or singleton physical line copy in one history. -/
theorem controls_ordered_mixed_line_copy (R : h.J → Ranks I) (j : I)
    (s : Finset I) (xs : List I) (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset I → I → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (shape : ∀ s i z,center (M s i z) (positive s i z) =
      branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (mixedPrefixScalar h U))
    (sectorGate : h.Controls (Physical.matrices P) (fun z => space (U z)))
    (completeSeen : ∀ z,complete z = true →
      prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs) z = true) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun z =>
      Register.control (mixedLine (U z) (complete z) (T z))
        (mixedLine (U z) (complete z) (T z))) := by
  let flags := prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs)
  let result := branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flags
  have gate := controls_ordered_mixed_prefix h U complete T physical P R j s xs
    isometry M positive available shape start
  exact History.controls_mixed_line_copy physical h P U complete T isometry result
    (fun z => (Fintype.card (A z × A z) : ℂ)⁻¹)
    (fun z => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    (mixedPrefix_positive h U complete T flags) gate sectorGate
    (mixedPrefix_final_shape h U complete T flags completeSeen)

include physical in
omit [(z : h.J) → DecidableEq (G z)] in
theorem controls_ordered_guarded_line_copy (R : h.J → Ranks I) (j : I)
    (s : Finset I) (xs : List I) (isometry : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset I → I → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (sectorGate : h.Controls (Physical.matrices P) (fun z => space (U z)))
    (sameSupport : ∀ s i z,
      powerAt (oneSidedGuardGram_positive (space (U z)) (M s i z)) 0 =
        guardedRangeSupport (space (U z)) (M s i z))
    (shape : ∀ s i z,guardedCenter (space (U z)) (M s i z) (positive s i z) =
      branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T)
        (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P)) (mixedPrefixScalar h U))
    (completeSeen : ∀ z,complete z = true →
      prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs) z = true) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun z =>
      Register.control (mixedLine (U z) (complete z) (T z))
        (mixedLine (U z) (complete z) (T z))) := by
  let flags := prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs)
  let result := branchChoice h (mixedPrefixScalar h U) (mixedPrefixComplete h U complete T) flags
  have gate := controls_ordered_guarded_prefix h U complete T physical P R j s xs
    isometry M positive available sectorGate sameSupport shape start
  exact History.controls_mixed_line_copy physical h P U complete T isometry result
    (fun z => (Fintype.card (A z × A z) : ℂ)⁻¹)
    (fun z => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    (mixedPrefix_positive h U complete T flags) gate sectorGate
    (mixedPrefix_final_shape h U complete T flags completeSeen)

end Holant.Pauli.UniformCenter
