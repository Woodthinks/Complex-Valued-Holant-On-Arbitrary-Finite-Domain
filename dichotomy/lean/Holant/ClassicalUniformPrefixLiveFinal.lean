import Holant.ClassicalUniformPrefixLiveFold

/-! Assemble a guarded fixed-order fold and copy, leaving dead history
branches with an empty line alphabet. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter Slot.Hilbert Change
open scoped Classical MatrixOrder ComplexOrder

variable {C D X J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype J] [DecidableEq J] {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  (H : Physical S) (h : History S) (P : Placement C D X)
  {A B I : h.J → Type}
  [∀ z,Fintype (A z)] [∀ z,DecidableEq (A z)] [∀ z,Nonempty (A z)]
  [∀ z,Fintype (B z)] [∀ z,DecidableEq (B z)] [∀ z,Nonempty (B z)]
  [∀ z,Fintype (I z)] [∀ z,AddCommGroup (I z)] [∀ z,DecidableEq (I z)]
  (U : ∀ z,Matrix X (A z × B z) ℂ) (live complete : h.J → Bool)
  (T : ∀ z,live z = true → complete z = true → Projective (A z) (I z))

include H in
theorem controls_ordered_live_line_copy (R : h.J → Ranks J) (j : J)
    (s : Finset J) (xs : List J) (iso : ∀ z,(U z)ᴴ * U z = 1)
    (M : Finset J → J → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (sectorGate : h.Controls (Physical.matrices P) (fun z => space (U z)))
    (sameSupport : ∀ s i z,
      powerAt (oneSidedGuardGram_positive (space (U z)) (M s i z)) 0 =
        guardedRangeSupport (space (U z)) (M s i z))
    (shape : ∀ s i z,guardedCenter (space (U z)) (M s i z) (positive s i z) =
      branchChoice h (liveMatrix h live (mixedPrefixScalar h U))
        (liveMatrix h live (mixedPrefixComplete h U (effectiveComplete h live complete)
          (effectivePacket h live complete T))) (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P))
      (liveMatrix h live (mixedPrefixScalar h U)))
    (seen : ∀ z,live z = true → complete z = true →
      prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs) z = true) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun z =>
      Register.control (liveLine (U z) (live z) (complete z) (T z))
        (liveLine (U z) (live z) (complete z) (T z))) := by
  let flags := prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs)
  let result := branchChoice h (liveMatrix h live (mixedPrefixScalar h U))
    (liveMatrix h live (mixedPrefixComplete h U (effectiveComplete h live complete)
      (effectivePacket h live complete T))) flags
  have gate := controls_ordered_live_guarded_prefix h H P U live complete T R j s xs iso
    M positive available sectorGate sameSupport shape start
  have resultPositive (z : h.J) : (result z).PosSemidef := by
    cases active : live z with
    | false =>
        cases flags z <;> simpa [result,branchChoice,liveMatrix,active] using
          (Matrix.PosSemidef.zero : (0 : Op ((X × X) × (X × X))).PosSemidef)
    | true =>
        simpa [result,branchChoice,liveMatrix,active] using
          mixedPrefix_positive h U (effectiveComplete h live complete) (effectivePacket h live complete T) flags z
  exact controls_live_line_copy H h P U live complete T iso result
    (fun z => (Fintype.card (A z × A z) : ℂ)⁻¹)
    (fun z => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) resultPositive gate sectorGate
    (live_fold_shape h U live complete T flags seen)

end Holant.Pauli.History
