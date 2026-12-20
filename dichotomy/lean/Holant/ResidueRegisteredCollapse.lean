import Holant.ResidueRegisteredBranch

/-! Collapse all compatible live local histories onto their common
sector register. A sector is complete when one of its histories is
complete. Every other live history contributes within that span. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} (W : N.Profile p) (i : W.L.I)

variable [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] (H : Physical S)
  (h : History S) (tag : h.J → W.J) (live full : h.J → Prop)
  (M : h.J → Op ((B p × B p) × (B p × B p)))

include H in
theorem realize_histories
    (read : Display.Reads S h.P h.E (N.position p) W.E tag)
    (gate : h.Controls (Physical.matrices (Physical.matrices (N.position p))) M)
    (pos : ∀ z,(M z).PosSemidef)
    (shape : ∀ z,CenterAt (W.L.position i (tag z)) (live z) (full z) (M z))
    (cover : ∀ j,∃ z,tag z = j ∧ live z)
    (f : W.J → Prop) (m : ∀ j,f j → W.Marked j i)
    (hit : ∀ j,f j ↔ ∃ z,tag z = j ∧ live z ∧ full z) :
    W.Realizes i f := by
  let g := W.blockHistory (tag h.val)
  have complete (z : h.J) (l : live z) (a : full z) :
      W.mask i f m (tag z) = M z := by
    obtain ⟨T,eq⟩ := W.branch_packet i H h tag live full M read gate pos shape z l a
    exact (W.mask_true i H m ((hit _).mpr ⟨z,rfl,l,a⟩) T).trans eq.symm
  refine ⟨m,controls_maximal H h g tag M read gate pos (W.mask i f m) ?_ ?_⟩
  · intro z
    by_cases l : live z
    · by_cases a : full z
      · obtain ⟨T,eq⟩ := W.branch_packet i H h tag live full M read gate pos shape z l a
        rw [complete z l a,eq]
        exact W.diagonal_idempotent i _ _
      rw [(shape z).2.1 l a]
      by_cases b : f (tag z)
      · let T := W.recover _ i (m _ b)
        rw [W.mask_true i H m b T]
        exact packet_absorbs_scalar _ T.T (W.L.position_iso i _) _
      rw [W.mask_false i m b]
      exact scalarSlotCenter_idempotent _ (W.L.position_iso i _)
    rw [(shape z).1 l,Matrix.mul_zero]
  · intro j
    change W.J at j
    by_cases b : f j
    · obtain ⟨z,e,l,a⟩ := (hit j).mp b
      refine ⟨z,e,1,one_ne_zero,?_⟩
      rw [one_smul,← e,complete z l a]
    obtain ⟨z,e,l⟩ := cover j
    have a : ¬full z := fun y => b ((hit j).mpr ⟨z,e,l,y⟩)
    refine ⟨z,e,1,one_ne_zero,?_⟩
    rw [one_smul,W.mask_false i m b,← e]
    exact (shape z).2.1 l a

end Holant.Pauli.Sites.Profile
