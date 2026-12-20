import Holant.MachineFibreCyclicRouting

/-! Determinacy at time zero gives the guide permission needed for every
one-step visit of the compact pairing, before following a cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 100000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Tour
open scoped Classical

variable {X I L : Type} [Field L] {m n b r : ℕ}
  {D : Local X I n b r L} {G : Guide n b} {x : X}
  {A : ActualVisits D G x} {P : Pairing m} {e : Fin m ↪o Fin n}

theorem CyclicRouting.permit_next (H : A.CyclicRouting P e) (s u : End m)
    (next : P.advance s = u) :
    A.pure (End.onWires e s) (End.onWires e u) ∧
      ∃ v w,G.go v = some w ∧ v.1 = End.onWires e s ∧ w.1 = End.onWires e u := by
  have pure := (H.next s (End.onWires e u)).mpr (congrArg (End.onWires e) next)
  have step := H.legal _ _ pure
  obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp (H.representative.2 _ ⟨_,step⟩)
  have matchEnd := (H.predictable _ (H.starting s) 0 _ _ .here .here _ step).2
    w (H.representative.1 _ _ hit)
  exact ⟨pure,_,w,hit,rfl,matchEnd⟩

end Holant.Oracle.Transfer.ActualVisits
