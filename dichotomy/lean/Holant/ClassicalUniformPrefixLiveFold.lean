import Holant.ClassicalUniformPrefixLive

/-! Zero history branches carry a zero center throughout the prefix
fold and have no line labels at the final copy. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Conditional History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (h : History S)

def liveMatrix (live : h.J → Bool) (M : h.J → Op ((X × X) × (X × X))) :
    h.J → Op ((X × X) × (X × X)) := fun j => if live j then M j else 0

theorem live_product_law (live : h.J → Bool)
    (scalar full : h.J → Op ((X × X) × (X × X)))
    (law : ∀ j a b,productRange (if a then full j else scalar j)
      (if b then full j else scalar j) = if a || b then full j else scalar j) :
    ∀ j a b,productRange (if a then liveMatrix h live full j else liveMatrix h live scalar j)
      (if b then liveMatrix h live full j else liveMatrix h live scalar j) =
        if a || b then liveMatrix h live full j else liveMatrix h live scalar j := by
  intro j a b
  cases active : live j with
  | false => simp [liveMatrix,active,productRange_zero_zero]
  | true => simpa [liveMatrix,active] using law j a b

variable [DecidableEq D] [Nonempty D] (physical : Physical S) (P : Placement C D X)

include physical in
theorem controls_live_prefix (live : h.J → Bool)
    (scalar full : h.J → Op ((X × X) × (X × X)))
    (law : ∀ j a b,productRange (if a then full j else scalar j)
      (if b then full j else scalar j) = if a || b then full j else scalar j)
    (initial : h.J → Bool) (stages : List (h.J → Bool))
    (start : h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (liveMatrix h live scalar) (liveMatrix h live full) initial))
    (available : ∀ flag ∈ stages,h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (liveMatrix h live scalar) (liveMatrix h live full) flag)) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (liveMatrix h live scalar) (liveMatrix h live full)
        (prefixFlag h initial stages)) :=
  controls_prefix_branchChoices h physical P (liveMatrix h live scalar) (liveMatrix h live full)
    (live_product_law h live scalar full law) initial stages start available

variable {A₀ B₀ I₀ : h.J → Type}
  [∀ z,Fintype (A₀ z)] [∀ z,DecidableEq (A₀ z)] [∀ z,Nonempty (A₀ z)]
  [∀ z,Fintype (B₀ z)] [∀ z,DecidableEq (B₀ z)] [∀ z,Nonempty (B₀ z)]
  [∀ z,Fintype (I₀ z)] [∀ z,AddCommGroup (I₀ z)] [∀ z,DecidableEq (I₀ z)]
  (U₀ : ∀ z,Matrix X (A₀ z × B₀ z) ℂ) (live complete : h.J → Bool)
  (T₀ : ∀ z,live z = true → complete z = true → Projective (A₀ z) (I₀ z))

def effectiveComplete (z : h.J) : Bool := live z && complete z

def effectivePacket (z : h.J) (enabled : effectiveComplete h live complete z = true) :
    Projective (A₀ z) (I₀ z) := by
  have both : live z = true ∧ complete z = true := by simpa [effectiveComplete] using enabled
  exact T₀ z both.1 both.2

omit [Fintype X] [DecidableEq X] in
theorem liveCenter_formula {A B I : Type}
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    [Fintype I] [AddCommGroup I] [DecidableEq I] (U : Matrix X (A × B) ℂ) (c : ℂ)
    (l d : Bool) (T : l = true → d = true → Projective A I) :
    liveCenter U c l d T =
      if hl : l = true then
        if hd : d = true then ∑ i,outer (packetLine U (T hl hd) i) else c • outer (space U)
      else 0 := by
  cases l <;> cases d <;> rfl

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] in
theorem live_fold_shape (flags : h.J → Bool)
    (seen : ∀ z,live z = true → complete z = true → flags z = true) (z : h.J) :
    branchChoice h (liveMatrix h live (mixedPrefixScalar h U₀))
      (liveMatrix h live (mixedPrefixComplete h U₀ (effectiveComplete h live complete)
        (effectivePacket h live complete T₀))) flags z =
      liveCenter (U₀ z) (Fintype.card (A₀ z × A₀ z) : ℂ)⁻¹
        (live z) (complete z) (T₀ z) := by
  rw [liveCenter_formula]
  by_cases hl : live z = true
  · by_cases hc : complete z = true
    · have enabled : effectiveComplete h live complete z = true := by simp [effectiveComplete,hl,hc]
      have found := seen z hl hc
      simp only [branchChoice,found,ite_true,liveMatrix,hl,mixedPrefixComplete,
        enabled,dite_true,hc]
      rfl
    have disabled : effectiveComplete h live complete z ≠ true := by simp [effectiveComplete,hc]
    simp [branchChoice,liveMatrix,mixedPrefixScalar,mixedPrefixComplete,
      disabled,scalarSlotCenter,hl,hc]
  simp [branchChoice,liveMatrix,hl]

include physical in
omit [(z : h.J) → DecidableEq (I₀ z)] in
theorem controls_ordered_live_guarded_prefix {J : Type} [Fintype J] [DecidableEq J]
    (R : h.J → Change.Ranks J) (j : J) (s : Finset J) (xs : List J)
    (iso : ∀ z,(U₀ z)ᴴ * U₀ z = 1)
    (M : Finset J → J → h.J → Op ((X × X) × (X × X)))
    (positive : ∀ s i z,(M s i z).PosSemidef)
    (available : ∀ s i,h.Controls (Physical.matrices (Physical.matrices P)) (M s i))
    (sectorGate : h.Controls (Physical.matrices P) (fun z => space (U₀ z)))
    (sameSupport : ∀ s i z,
      powerAt (oneSidedGuardGram_positive (space (U₀ z)) (M s i z)) 0 =
        guardedRangeSupport (space (U₀ z)) (M s i z))
    (shape : ∀ s i z,guardedCenter (space (U₀ z)) (M s i z) (positive s i z) =
      branchChoice h (liveMatrix h live (mixedPrefixScalar h U₀))
        (liveMatrix h live (mixedPrefixComplete h U₀ (effectiveComplete h live complete)
          (effectivePacket h live complete T₀))) (rankPrefixFlag h R j i s) z)
    (start : h.Controls (Physical.matrices (Physical.matrices P))
      (liveMatrix h live (mixedPrefixScalar h U₀))) :
    h.Controls (Physical.matrices (Physical.matrices P))
      (branchChoice h (liveMatrix h live (mixedPrefixScalar h U₀))
        (liveMatrix h live (mixedPrefixComplete h U₀ (effectiveComplete h live complete)
          (effectivePacket h live complete T₀)))
        (prefixFlag h (fun _ => false) (orderedPrefixFlags h R j s xs))) := by
  apply controls_live_prefix h physical P live (mixedPrefixScalar h U₀)
    (mixedPrefixComplete h U₀ (effectiveComplete h live complete) (effectivePacket h live complete T₀))
    (mixedPrefix_product h U₀ (effectiveComplete h live complete) (effectivePacket h live complete T₀) iso)
    (fun _ => false) (orderedPrefixFlags h R j s xs)
  · exact start
  · refine orderedPrefixFlags_available h R j s xs (P := fun flag =>
      h.Controls (Physical.matrices (Physical.matrices P))
        (branchChoice h (liveMatrix h live (mixedPrefixScalar h U₀))
          (liveMatrix h live (mixedPrefixComplete h U₀ (effectiveComplete h live complete)
            (effectivePacket h live complete T₀))) flag)) ?_
    intro t i
    have gate := History.controls_guarded_center_of_support physical h P (M t i) (fun z => space (U₀ z))
      (positive t i) (available t i) sectorGate
      (fun z => (space_positive (U₀ z)).isHermitian.eq) (sameSupport t i)
    have eq := funext (shape t i)
    rw [eq] at gate
    exact gate


end Holant.Pauli.UniformCenter
