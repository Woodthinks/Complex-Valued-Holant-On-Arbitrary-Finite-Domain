import Holant.MachinePreparedRegistered
import Holant.MachineTransitionNativeFibreClear
import Holant.ClassicalRouteActualTerminal

/-! Transfer the physical prefix bound and the three local route
certificates to the regrouped input panel. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum Oracle.Transfer Oracle.Tour Oracle.Routing
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {α A X Y O K I : Type} [Fintype α] [DecidableEq α] [Fintype A] [DecidableEq A] [Nonempty A]
  {G : Bundle α} {S : Set (Gate G A)} [CommRing O] [Field K] [DecidableEq K]
  {b d n : ℕ} {φ : O →+* ℂ} {ρ : O →+* K}
  {C : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}

theorem Passage.Local.prefix_width {L : Passage S φ ρ C B}
    (m : L.Local) (H : Physical S) (i : Fin (n+2)) :
    (B.schedule.run.names i).length ≤ b*b*d^4 :=
  (m.forward.total i).trans (L.cert.bound H i)

theorem limited_of_physical_routes (D : Oracle.Transfer.Local Y I n b d K) (g : Guide n b)
    (H : Physical S)
    (physical : ∀ p : Oracle.Tour.Path n, p.Proper → g.Permits p →
      ∃ (C : Oracle.Transfer.Visits X b d ℂ p.steps)
        (L : Passage S φ ρ C (D.data p)), L.Local) :
    D.Limited g (b*b*d^4) := by
  intro p proper permits i
  obtain ⟨C,L,m⟩ := physical p proper permits
  exact m.prefix_width H i

variable {w n₀ : ℕ} {U : Oracle.Sorted (Oracle.Routing.Alphabet w)}
  (T : Site U n₀ b d K) (V : Oracle.Sorted (Oracle.Routing.Alphabet w)) (guide : Guide n₀ b)
  (π : Equiv.Perm (Fin d × Fin d)) (limit : T.Limited guide w)

local notation "Panel" => Site.panelRegrouped T V guide π limit

theorem regrouped_panel_local (read : Site.Reads T) : (Panel).Local :=
  Site.local_of_regrouped_reads T V guide π read limit

theorem regrouped_panel_checks (base : (Panel).row) {F : ClassicalSum.Family (Panel).D}
    (checks : ∀ j, Checks F φ ρ (sorts Panel) ((Panel).batch.trial j) (Panel).physical (fun y => (Panel).aux y j)) :
    ∀ q, (F.integral φ).Realizes ρ (sorts Panel) ((Panel).constraint base q).rel :=
  all Panel base checks

end Holant.Pauli.Route

namespace Holant.Oracle.Routing.Routed

open ClassicalSum Matrix Oracle.Tour
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

variable {K O : Type} [Field K] [DecidableEq K] [CommRing O] [IsDomain O]
  {d b w : ℕ} (R : Routed w K d b) {φ : O →+* ℂ} {ρ : O →+* K}

theorem good_with_trials (locality : R.P.Local)
    (lines : ∀ y : R.P.row, Block.lines (R.frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔
      ∀ i, (R.conditions i).test y = true)
    (clear : ∀ c, (∑ l, Block.lines (R.frame c) l) ≠ 0 →
      (Block.clear (R.frame c) ↔ ∀ j, (R.P.batch.trial j).accepts c))
    (F : ClassicalSum.Family R.P.D) (hφ : Function.Injective φ) (units : RowTestSupply ρ)
    (tests : ∀ i, F.Valid φ ρ R.sorts (R.conditions i))
    (trials : ∀ j, Pauli.Route.Checks F φ ρ R.sorts (R.P.batch.trial j) R.P.physical (fun y => R.P.aux y j))
    (valueLines : F.residue φ ρ R.sorts (fun y : R.P.row => Block.lines (R.frame (Layout.physical y)) (Layout.lines y)))
    (value : F.residue φ ρ R.sorts (fun y : R.P.row => Block.contraction (R.frame (Layout.physical y)))) :
    R.Good :=
  ⟨locality,lines,clear,O,inferInstance,inferInstance,φ,ρ,F,hφ,units,tests,
    Pauli.Route.all R.P R.base trials,valueLines,value⟩

end Holant.Oracle.Routing.Routed
