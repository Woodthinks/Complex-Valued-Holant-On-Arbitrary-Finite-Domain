import Holant.MachineTransitionSchedule
import Holant.MachineRouteProgram

/-! Replace only the last test of a route by its native spin trace.
The reachable map keys and both transition relations are shared with
the double-display schedule. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Transfer.Schedule

open Routing

variable {X K : Type} [Field K] [DecidableEq K] {b d : ℕ}
  (S : Schedule X b d K) (wins : Key b d K → Bool)

def withTerminal : Test X := { S.run.test with terminal := fun j => wins (S.run.key _ j) }

theorem computes_with_terminal {x : X} (h : S.available x) (z : Fin (S.steps+1) → Key b d K)
    (start : S.enter x = some (z 0))
    (step : ∀ i : Fin S.steps, (S.action i x).bind (attach (z i.castSucc)) = some (z i.succ)) :
    (S.withTerminal wins).accepts x ↔ wins (z (Fin.last _)) = true := by
  let P := S.run
  constructor
  · rintro ⟨a,ha,hs,hw⟩
    have same (i : Fin (S.steps+1)) : P.key i (a i) = z i := by
      induction i using Fin.induction with
      | zero => exact Option.some.inj ((of_decide_eq_true ha).symm.trans start)
      | succ i ih =>
        have he : (S.action i x).bind (attach (P.key i.castSucc (a i.castSucc))) =
            some (P.key i.succ (a i.succ)) := of_decide_eq_true (hs i)
        rw [ih] at he
        exact Option.some.inj (he.symm.trans (step i))
    change wins (P.key (Fin.last _) (a (Fin.last _))) = true at hw
    exact (congrArg wins (same (Fin.last S.steps))).symm.trans hw
  · intro hw
    have reaches (i : Fin (S.steps+1)) : z i ∈ P.names i := by
      induction i using Fin.induction with
      | zero =>
        exact Eq.mpr (congrArg (fun l => z 0 ∈ l) P.names_start)
          (List.mem_dedup.mpr (h.1 _ start))
      | succ i ih =>
        exact Eq.mpr (congrArg (fun l => z i.succ ∈ l) (P.names_next i))
          (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨z i.castSucc,ih,(S.covered h).2 i _ _ (step i)⟩))
    choose a e using fun i => List.mem_iff_get.mp (reaches i)
    have same (i : Fin (S.steps+1)) : P.key i (a i) = z i := e i
    refine ⟨a,decide_eq_true ?_,fun i => decide_eq_true ?_,?_⟩
    · exact start.trans (congrArg some (same 0).symm)
    · exact ((congrArg (P.act i x) (same i.castSucc)).trans (step i)).trans
        (congrArg some (same i.succ).symm)
    · change wins (P.key (Fin.last _) (a (Fin.last _))) = true
      exact (congrArg wins (same (Fin.last S.steps))).trans hw

section Access

variable {U : Type} {enc : U → Word} {X K : U → Type}
  [∀ u,Field (K u)] [∀ u,DecidableEq (K u)]
  {b d w : ℕ} {x : ∀ u,X u → Word} {name : ∀ u,Key b d (K u) → Word}
  {S : ∀ u,Schedule (X u) b d (K u)} (wins : ∀ u,Key b d (K u) → Bool)

theorem access_with_terminal (h : KeyAccess enc x name (fun u => (S u).run) w)
    (read : ∀ {Y : Type} {src : Y → Word} (r : Y → U) (u : ∀ j,Key b d (K (r j))),
      Computes src (fun j => enc (r j)) → Tape src (fun j => name (r j)) u →
      Tests src (fun j => wins (r j) (u j))) :
    Access enc x (fun u => (S u).withTerminal (wins u)) w where
  steps := h.access.steps
  width := h.access.width
  size := h.access.size
  start := h.access.start
  transition := h.access.transition
  terminal r v hr hv := read r _ hr ((h.read r hr).key (i := fun j => Fin.last (S (r j)).steps)
    (j := v) (h.steps.read r hr) hv)

end Access
end Holant.Oracle.Transfer.Schedule
