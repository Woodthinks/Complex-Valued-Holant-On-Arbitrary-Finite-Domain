import Holant.MachineRouteNativeActualData
import Holant.MachineTransitionEnumerate

/-! The same numerical local reads supply the physical half of a native
guide and compile every regrouped trial in the bounded program. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Transfer

open Matrix Tour Routing ClassicalSum.Cycle ClassicalSum.Cycle.Transition

section Actual

variable {K : Type} [Field K] {S : Schema} {n b d : ℕ}
  (V : VisitsAt S n b d K) (base : Transitions.Row S.D) (read : V.Reads)
  (G : Guide n b) (x : Transitions.Row S.D)

def VisitsAt.actualVisits (label : End n → Fin b) (sector : End n → Matrix (Fin d) (Fin d) K)
    (transfer : End n → End n → Box d K) (pure : End n → End n → Prop)
    (initial : ∀ s,V.start s x = some (label s,label s,Y (sector s)))
    (option : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
      V.step s t x = some (label s,label t,transfer s t))
    (physical : ∀ s t, (∃ u v, G.go u = some v ∧ u.1 = s ∧ v.1 = t) →
      ∃ M, Step (sector s) (sector t) M (transfer s t) (pure s t)) :
    ActualVisits (V.localTable base) G x where
  label := label
  sector := sector
  transfer := transfer
  pure := pure
  seen := V.supported base read x
  initial := initial
  option := option
  step := physical

end Actual

section Programs

variable {U : Type} {enc : U → Word} {K X I : U → Type} {e : Index K}
  {n : U → ℕ} {b d w : ℕ} {x : ∀ u, X u → Word}
  {T : ∀ u, Local (X u) (I u) (n u) b d (K u)}
  [∀ u, Field (K u)] [∀ u, DecidableEq (K u)]

theorem Locally.readable_regrouped (h : Locally enc x e T) {G : ∀ u, Guide (n u) b} (g : Guided enc G)
    (ops : e.RingOps false (fun _ => True) enc) (a : ∀ u, (T u).Limited (G u) w)
    (π : Equiv.Perm (Fin d × Fin d)) :
    Readable enc x (fun u => (T u).batchRegrouped (G u) π) w := by
  apply g.tests (T := fun u p => ((T u).data p).schedule.withTerminal (terminalRegrouped π))
  intro Y src r p hr hp proper permits
  exact ((h.read r hr).source hp).compile_regrouped (ops.read r hr) π
    (fun y => a _ (p y) (proper y) (permits y))

end Programs
end Holant.Oracle.Transfer
