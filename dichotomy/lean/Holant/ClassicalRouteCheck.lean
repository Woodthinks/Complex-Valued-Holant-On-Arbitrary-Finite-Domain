import Holant.ClassicalRouteSignals
import Holant.ClassicalRouteDescent

/-!
# Trial validity for the residue schedule

A closed schedule uses the same endpoint frame, physical placement,
and reduced block list at its two ends. Initial and extension tests
are transported along the label equivalences. The last test is
evaluated directly in the reduced field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Display Lists
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X Y σ I O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {D' : σ → Type} [∀ u, Fintype (D' u)] [Fintype I] [DecidableEq I]
  {s : I → σ} [CommRing O] [Field K] [DecidableEq K] [Fintype K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K} {L : Passage S φ ρ A B}

namespace Passage

structure Closed (L : Passage S φ ρ A B) : Prop where
  position : L.cert.site (Fin.last _) = L.cert.site 0
  frame : L.frame (Fin.last _) = L.frame 0
  blocks : L.model.E (Fin.last _) = L.model.E 0
  orth : ∀ i j, i ≠ j → L.model.E 0 i * L.model.E 0 j = 0

variable {W : Catalog S D'} {M : Menus L.cert} {x : Tuple D' s → X}
  {t : ∀ i, Tuple D' s → A.schedule.Label i}
  (m : L.Local) (H : Physical S)

abbrev lastLabel (m : L.Local) (H : Physical S) (j : A.schedule.Label (Fin.last _)) :=
  B.schedule.key (Fin.last _) (m.labels H (Fin.last _) j)

theorem terminal_valid (h : Observes W s M x t) (e : Closed L) :
    ((W.family H).integral φ).Realizes ρ s
      {z | Oracle.Transfer.terminal (lastLabel m H (t (Fin.last _) z)) = true} := by
  have g := M.prefixNamed H (Fin.last _)
  have hg := (show ∀ V, V = L.cert.site 0 → Available S
      (records (L.cert.site 0) (L.cert.site (Fin.last _)))
      (record (payload A.schedule (Fin.last _))) V.dual (L.cert.site 0)
      (payload A.schedule (Fin.last _)) → Available S
      (records (L.cert.site 0) (L.cert.site (Fin.last _)))
      (record (payload A.schedule (Fin.last _))) (L.cert.site 0).dual (L.cert.site 0)
      (payload A.schedule (Fin.last _)) from fun _ hv h => hv ▸ h)
    _ e.position g.acts
  let r := lastLabel m H
  have ht (j) := m.forward.linked (m.reverse H) (Fin.last _) j
  have hr (j) : L.comparison.reads (L.frame 0) (L.frame 0)
      (payload A.schedule (Fin.last _) j) (r j).2.2 := by
    have hy := (ht j).2.2.2.2
    rw [e.frame] at hy
    exact hy
  have hs (j) : StepAt (L.model.E 0 (r j).1) (L.model.E 0 (r j).2.1) (r j).2.2 := by
    have hy := L.model.product (ht j).2.1
    rw [e.blocks] at hy
    exact hy
  have hq := Route.terminal_of_moments W H g.code (h.read (Fin.last _)) hg
    (fun j => L.comparison.moment (hr j))
    (fun j => (r j).1) (fun j => (r j).2.1) (L.model.E 0) e.orth hs
  simpa only [Oracle.Transfer.terminal,decide_eq_true_eq,r] using hq

end Passage

end Route

end Holant.Pauli

