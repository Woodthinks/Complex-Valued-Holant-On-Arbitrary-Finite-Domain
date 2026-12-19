import Holant.ClassicalRouteSpinPassage
import Holant.MachineRouteNativeActualModel

/-! The closed terminal model names the same return as the numerical
guide. Take the inverse prefix-label transport at its selected key. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Route.SpinPassage

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Chart.Transfer Oracle.Transfer
open scoped Classical

variable {α D X Y I Ω O K L : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K] [DecidableEq K] [Field L]
  [Fintype Ω] [DecidableEq Ω] {length b d r : ℕ}
  {localTable : Oracle.Transfer.Local Y I length b d K} {guide : Oracle.Tour.Guide length b}
  {y : Y} {pairing : Oracle.Tour.Pairing length} {T : Oracle.Tour.End length → Matrix (Fin r) (Fin r) K}
  (N : NativeActual localTable guide y pairing T) (p : Oracle.Tour.Path length)
  {A : Oracle.Transfer.Visits X b d ℂ p.steps}
  (P : SpinPassage S Ω L A (localTable.data p))
  {e : Fin d ≃ Ω × Ω} {φ : O →+* ℂ} {ρ : O →+* L} {j : K →+* L} {hφ : Function.Injective φ}

local notation "Pass" => P.passage e φ ρ j hφ

theorem native_key (H : Physical S) (m : (Pass).Local) (f : guide.Permits p) :
    ∃ a : A.schedule.Label (Fin.last _), Passage.lastLabel m H a = N.returnKey p := by
  obtain ⟨k,hk⟩ := N.return_key_named p f
  refine ⟨(m.labels H (Fin.last _)).symm k,?_⟩
  unfold Passage.lastLabel
  exact (congrArg ((localTable.data p).schedule.key (Fin.last _))
    ((m.labels H (Fin.last _)).apply_symm_apply k)).trans hk

theorem native_model_eq (H : Physical S) (m : (Pass).Local)
    {a : A.schedule.Label (Fin.last _)} (h : Passage.lastLabel m H a = N.returnKey p) :
    (P.returnTransfer H m a).map j = (N.unnumberedReturn e p).map j := by
  simp only [SpinPassage.returnTransfer,h,NativeActual.returnKey,NativeActual.unnumberedReturn]

theorem native_key_closed (H : Physical S) (m : (Pass).Local) (f : guide.Permits p)
    (models : P.TerminalModel H m) : Nonempty (ClosedNativeReturn ((N.unnumberedReturn e p).map j)) := by
  obtain ⟨a,ha⟩ := P.native_key N p H m f
  have same : (Passage.lastLabel m H a).1 = (Passage.lastLabel m H a).2.1 := by
    rw [ha]
    rfl
  exact ⟨P.native_model_eq N p H m ha ▸ models.closed a same⟩

end Holant.Pauli.Route.SpinPassage
