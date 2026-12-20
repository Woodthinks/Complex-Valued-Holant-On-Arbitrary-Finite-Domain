import Holant.ClassicalUniformPrefixMixed

/-! Zero history branches carry a zero center throughout the prefix
fold and have no line labels at the final copy. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Conditional History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem productRange_zero_zero : productRange (0 : Op (X × X)) 0 = 0 := by
  have zero : Link.fuse ((0 : Op (X × X)) ⊗ₖ (0 : Op (X × X))) = 0 := by
    ext a b
    simp [Link.fuse_entry]
  have positive : (Link.fuse ((0 : Op (X × X)) ⊗ₖ (0 : Op (X × X))) *
      (Link.fuse ((0 : Op (X × X)) ⊗ₖ (0 : Op (X × X))))ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose _
  have support : SupportOf (Link.fuse ((0 : Op (X × X)) ⊗ₖ (0 : Op (X × X))) *
      (Link.fuse ((0 : Op (X × X)) ⊗ₖ (0 : Op (X × X))))ᴴ) 0 := by
    rw [zero]
    exact ⟨by simp,by simp,fun _ _ => by simp⟩
  exact (support.eq_powerAt positive).symm

def LiveIndex (live complete : Bool) (I : Type) := if live then LineIndex complete I else Fin 0

instance liveIndexFintype {I : Type} [Fintype I] (live complete : Bool) :
    Fintype (LiveIndex live complete I) := by
  cases live <;> dsimp [LiveIndex] <;> infer_instance

noncomputable instance liveIndexDecidableEq {I : Type} (live complete : Bool) :
    DecidableEq (LiveIndex live complete I) := Classical.decEq _

def liveLine {A B I : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I] [DecidableEq I]
    (U : Matrix X (A × B) ℂ) :
    (live complete : Bool) → (live = true → complete = true → Projective A I) →
      LiveIndex live complete I → Op (X × X)
  | false, _, _, i => Fin.elim0 i
  | true, complete, T, i => mixedLine U complete (T rfl) i

def liveCenter {A B I : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I] [DecidableEq I]
    (U : Matrix X (A × B) ℂ) (c : ℂ) :
    (live complete : Bool) → (live = true → complete = true → Projective A I) →
      Op ((X × X) × (X × X))
  | false, _, _ => 0
  | true, complete, T => mixedCenter U c complete (T rfl)

variable {A B I : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I] [DecidableEq I]

theorem liveLine_sectors (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1)
    (live complete : Bool) (T : live = true → complete = true → Projective A I) :
    Sectors (liveLine U live complete T) := by
  cases live with
  | false => constructor <;> intro i <;> exact Fin.elim0 i
  | true => exact mixedLine_sectors U iso complete (T rfl)

theorem liveLine_trace (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1)
    (live complete : Bool) (T : live = true → complete = true → Projective A I)
    (i : LiveIndex live complete I) : trace (liveLine U live complete T i) = 1 := by
  cases live with
  | false => exact Fin.elim0 i
  | true => exact mixedLine_trace U iso complete (T rfl) i

theorem liveLine_rankOne (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1)
    (live complete : Bool) (T : live = true → complete = true → Projective A I)
    (i : LiveIndex live complete I) :
    ∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      liveLine U live complete T i = c • Matrix.vecMulVec v (star v) := by
  cases live with
  | false => exact Fin.elim0 i
  | true => exact mixedLine_rankOne U iso complete (T rfl) i

theorem guarded_live_center (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1) (c : ℂ)
    (live complete : Bool) (T : live = true → complete = true → Projective A I) :
    paired (space U) (space U) * lineWeave (liveCenter U c live complete T) *
      paired (space U) (space U) = mixedWeaveWeight (A := A) (B := B) (I := I) c complete •
        ∑ i,outer (liveLine U live complete T i) := by
  cases live with
  | false =>
      have zero : (∑ i,outer (liveLine U false complete T i)) = 0 :=
        Finset.sum_eq_zero fun i _ => Fin.elim0 i
      rw [zero]
      simp [liveCenter,lineWeave]
  | true => exact guarded_mixed_center U iso c complete (T rfl)

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {A B I : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  [∀ j,Fintype (I j)] [∀ j,AddCommGroup (I j)] [∀ j,DecidableEq (I j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ) (live complete : h.J → Bool)
  (T : ∀ j,live j = true → complete j = true → Projective (A j) (I j))

include H in
theorem controls_live_line_copy (iso : ∀ j,(U j)ᴴ * U j = 1)
    (M : h.J → Op ((X × X) × (X × X))) (c : h.J → ℂ)
    (cLive : ∀ j,c j ≠ 0) (positive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) (fun j => space (U j)))
    (shape : ∀ j,M j = liveCenter (U j) (c j) (live j) (complete j) (T j)) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun j =>
      Register.control (liveLine (U j) (live j) (complete j) (T j))
        (liveLine (U j) (live j) (complete j) (T j))) := by
  apply controls_guarded_weave_copy H h P
    (fun j => liveLine (U j) (live j) (complete j) (T j))
    (fun j => space (U j)) M positive centerGate sectorGate
    (fun j => (space_positive (U j)).isHermitian.eq)
    (fun j => liveLine_sectors (U j) (iso j) (live j) (complete j) (T j))
    (fun j => liveLine_trace (U j) (iso j) (live j) (complete j) (T j))
    (fun j => liveLine_rankOne (U j) (iso j) (live j) (complete j) (T j))
    (fun j => mixedWeaveWeight (A := A j) (B := B j) (I := I j) (c j) (complete j))
    (fun j => mixedWeaveWeight_ne (cLive j) (complete j))
  intro j
  rw [shape j]
  exact guarded_live_center (U j) (iso j) (c j) (live j) (complete j) (T j)

end Holant.Pauli.History
