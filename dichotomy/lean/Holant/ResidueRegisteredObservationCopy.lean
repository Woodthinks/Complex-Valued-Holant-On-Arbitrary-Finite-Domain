import Holant.ResidueRegisteredObservation

/-! A complete occupied branch yields an actual copied packet, using
the entire controlled operation and retaining the selected history value. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ) (live full : Prop) (M : Op ((X × X) × (X × X)))

theorem CenterChoice.full_copy (r : CenterChoice U live full M)
    (l : live) (f : full) :
    let T := r.basis (decide_eq_true l) (decide_eq_true f)
    let L := liveLine U (decide live) (decide full) r.basis
    Register.control L L =
      expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) := by
  have aux (a b : Bool) (T : a = true → b = true → Projective A (Fin r.n))
      (ha : a = true) (hb : b = true) :
      let L := liveLine U a b T
      Register.control L L =
        expand (lift U ⊗ₖ lift U)
          (Register.control (T ha hb).lineProjector (T ha hb).lineProjector) := by
    subst a b
    dsimp only
    rw [← MatchedSpace.control_expand]
    rfl
  exact aux _ _ r.basis (decide_eq_true l) (decide_eq_true f)

end Holant.Pauli.Slot.Hilbert

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {base : Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {A B : h.J → Type}
  [∀ j,Fintype (A j)] [∀ j,DecidableEq (A j)] [∀ j,Nonempty (A j)]
  [∀ j,Fintype (B j)] [∀ j,DecidableEq (B j)] [∀ j,Nonempty (B j)]
  (U : ∀ j,Matrix X (A j × B j) ℂ) (live full : h.J → Prop)
  (M : h.J → Op ((X × X) × (X × X)))

include H in
theorem copies_of_center (iso : ∀ j,(U j)ᴴ * U j = 1)
    (positive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) (fun j => space (U j)))
    (shape : ∀ j,CenterAt (U j) (live j) (full j) (M j))
    (j : h.J) (l : live j) (f : full j) :
    ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective (A j) (Fin n)),
      M j = ∑ t,Channel.outer (packetLine (U j) T t) ∧
      ∃ k : History S,k.Copies P (fun i => Slot.action (U j) (T.U i)) := by
  let R := fun t => Classical.choice (choose_center _ _ _ _ (shape t))
  let c := fun t => (Fintype.card (A t × A t) : ℂ)⁻¹
  have read := controls_live_line_copy H h P U
    (fun i => decide (live i)) (fun i => decide (full i)) (fun i => (R i).basis) iso M c
    (fun i => inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    positive centerGate sectorGate (fun i => (R i).shape)
  let k : History S := { h with val := j }
  let T := (R j).basis (decide_eq_true l) (decide_eq_true f)
  refine ⟨(R j).n,(R j).group,T,CenterChoice.full_value _ _ _ _ (R j) l f,k,?_⟩
  apply (copied_iff _ _).mp
  exact ⟨_,read,CenterChoice.full_copy _ _ _ _ (R j) l f⟩

end Holant.Pauli.History
