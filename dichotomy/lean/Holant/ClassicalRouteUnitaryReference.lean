import Holant.ClassicalRouteNormalizedGate

/-! The physical return read from an actual schedule can be made unitary
on the occupied edge. The resulting block coefficients remain exactly
the original inverse powers up to nonzero scalars. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Gauge
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open Slot.Toral
open scoped Classical ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

theorem Schedule.unitary_reference (H : Pauli.Physical S) (hf : W.Flat f) {x : W.Formal}
    (s : Schedule W he x x) {scale : ℕ} (hm : 0 < scale)
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale) :
    ∃ (M : ∀ j, Op (SpaceAt (pointAt x j))) (n : ℕ),
      0 < n ∧ n ≤ Fintype.card (D × D) ^ Fintype.card (W.item x.1).J ∧
      (∀ j, (W.Travel f (pointAt x j) (pointAt x j) (M j) ∧ w.reference j = W.liftMap (M j)) ∨
        (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧ M j = 1)) ∧
      ∃ R : Rot (N.Kept x.1), R.val ∈ N.returnSet x.1 ∧
        ∃ z : (W.item x.1).J → ℂ, (∀ j, z j ≠ 0) ∧
          expand (N.inclusion x.1) R.val = ∑ j, z j •
            Slot.action ((W.item x.1).L.position x.2 j) ((M j)ᴴ ^ (w.power*n)) := by
  obtain ⟨M,n,hn,hb,hM,z,hz,hg⟩ := s.ordinary_reference H hf hm w
  let profile := W.item x.1
  let V' := profile.L.position x.2
  let E := profile.E
  let Q := fun j => (M j)ᴴ ^ (w.power*n)
  let A := fun j => Slot.action (V' j) (Q j)
  have hi (j : profile.J) : (V' j)ᴴ * V' j = 1 := profile.L.position_iso x.2 j
  have hE (j : profile.J) : Slot.action (V' j) 1 = E j := by
    rw [Slot.action_one]
    exact profile.L.position_range x.2 j
  have ha (j : profile.J) : E j * A j = A j := by
    rw [← hE j,show A j = Slot.action (V' j) (Q j) from rfl,Slot.action_mul (hi j),Matrix.one_mul]
  have ha' (j : profile.J) : A j * E j = A j := by
    rw [← hE j,show A j = Slot.action (V' j) (Q j) from rfl,Slot.action_mul (hi j),Matrix.mul_one]
  have hU (j : profile.J) : Proportional (M j) := by
    rcases hM j with ⟨h,_⟩|⟨_,h⟩
    · exact h.proportional hf
    rw [h]
    exact Proportional.id
  have hP (j : profile.J) : Proportional (Q j) := (hU j).adjoint.pow _
  have hGram (j : profile.J) : (A j)ᴴ * A j = normFactor (Q j) • E j := by
    change (Slot.action (V' j) (Q j))ᴴ * Slot.action (V' j) (Q j) = _
    rw [Slot.action_star,Slot.action_mul (hi j),(hP j).factor.2.2,map_smul,hE]
  exact ⟨M,n,hn,hb,hM,weighted_polar H profile.panel.sectors (N.inclusion x.1)
    (N.oriented x.1).iso profile.panel.total ha ha' (fun j => normFactor (Q j))
    (fun j => (hP j).factor.1) hGram hz hg⟩

end Holant.Pauli.Sites.Selection
