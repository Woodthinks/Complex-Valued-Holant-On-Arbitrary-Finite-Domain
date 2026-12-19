import Holant.ClassicalRouteSpinComparison
import Holant.ClassicalRouteRegroupedPrefix
import Holant.ClassicalRoutePoweredTrial
import Holant.MachineRouteTerminalModel
import Holant.MachineRouteRegroupedTest

/-! A paired spin passage supplies the ordinary local comparisons and
the native terminal certificate through the same integral lifts. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Family ClassicalSum.Cycle
  Oracle.Chart.Transfer Oracle.Transfer Display
open scoped MatrixOrder ComplexOrder Kronecker Classical

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X Y Ω O K L : Type} [Fintype α] [DecidableEq α] [Fintype D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K] [Field L]
  [Fintype Ω] [DecidableEq Ω]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}

structure SpinPassage (S : Set (Gate G D)) (Ω L : Type) [Fintype Ω] [DecidableEq Ω] [Field L]
    (A : Oracle.Transfer.Visits X b d ℂ n) (B : Oracle.Transfer.Visits Y b d K n) where
  cert : Lists S A.schedule
  model : Model B
  hermitian : ∀ k, (cert.E 0 k)ᴴ = cert.E 0 k
  frame : Fin (n+2) → SpinFrame Ω L

namespace SpinPassage

variable (P : SpinPassage S Ω L A B)
  {e : Fin d ≃ Ω × Ω} {φ : O →+* ℂ} {ρ : O →+* L} {j : K →+* L} {hφ : Function.Injective φ}

def passage (e : Fin d ≃ Ω × Ω) (φ : O →+* ℂ) (ρ : O →+* L) (j : K →+* L) (hφ : Function.Injective φ) :
    Passage S (φ.comp (residueDomain ρ j).subtype) (residueRestrict ρ j) A B where
  cert := P.cert
  model := P.model
  hermitian := P.hermitian
  comparison := Comparison.ofSpinFrames e φ ρ j hφ
  frame := P.frame

local notation "Pass" => P.passage e φ ρ j hφ

variable [DecidableEq D] [DecidableEq K]

theorem linked_return (H : Physical S) (m : (Pass).Local) (endFrame : P.frame (Fin.last _) = P.frame 0)
    (a : A.schedule.Label (Fin.last _)) :
    (Comparison.ofSpinFrames e φ ρ j hφ).reads (P.frame 0) (P.frame 0)
      (Lists.payload A.schedule (Fin.last _) a) (Passage.lastLabel m H a).2.2 := by
  have h := (m.forward.linked (m.reverse H) (Fin.last _) a).2.2.2.2
  change (Comparison.ofSpinFrames e φ ρ j hφ).reads (P.frame 0) (P.frame (Fin.last _))
    (Lists.payload A.schedule (Fin.last _) a) (Passage.lastLabel m H a).2.2 at h
  rwa [endFrame] at h

def returnTransfer (H : Physical S) (m : (Pass).Local) (a : A.schedule.Label (Fin.last _)) : MapOn (Ω × Ω) K :=
  unnumberTransfer e (Passage.lastLabel m H a).2.2

structure TerminalModel (H : Physical S) (m : (Pass).Local) where
  closed : ∀ a : A.schedule.Label (Fin.last _),
    (Passage.lastLabel m H a).1 = (Passage.lastLabel m H a).2.1 →
      ClosedNativeReturn ((P.returnTransfer H m a).map j)
  mismatch : ∀ a : A.schedule.Label (Fin.last _),
    (Passage.lastLabel m H a).1 ≠ (Passage.lastLabel m H a).2.1 →
      partialTrace (regroupMap ((P.returnTransfer H m a).map j)) = 0

variable [Fintype K]
  {σ I : Type} {D' : σ → Type} [∀ u,Fintype (D' u)] [Fintype I] [DecidableEq I]
  {s : I → σ} {W : Catalog S D'} {M : Menus P.cert} {x : Tuple D' s → X}

theorem terminal_valid (H : Physical S) (m : (Pass).Local) (ending : (Pass).Closed)
    {Q : Placement α D Ω} (fit : Placement.Order (Physical.matrices Q) (P.cert.site 0) e.symm)
    (models : P.TerminalModel H m) {t : ∀ i, Tuple D' s → A.schedule.Label i}
    (h : Observes W s M x t) :
    ((W.family H).integral (φ.comp (residueDomain ρ j).subtype)).Realizes (residueRestrict ρ j) s
      {z | terminalRegrouped (numberedRegroup e) (Passage.lastLabel m H (t (Fin.last _) z)) = true} := by
  let src (a : A.schedule.Label (Fin.last _)) := (Passage.lastLabel m H a).1
  let dst (a : A.schedule.Label (Fin.last _)) := (Passage.lastLabel m H a).2.1
  obtain ⟨power,hpower,tests⟩ := regrouped_terminal_models j (P.returnTransfer H m) src dst
    models.closed models.mismatch
  refine Passage.terminal_regrouped_valid m H h ending.position e fit hpower
    (terminalRegrouped (numberedRegroup e)) (v := fun a => gate power (regroupMap (P.returnTransfer H m a))) ?_ ?_
  · intro a
    exact Comparison.regrouped_moment_ofSpinFrames (P.linked_return H m ending.frame a) power
  · intro a
    refine (tests a).trans ?_
    rw [terminalRegrouped,decide_eq_true_eq]
    exact and_congr Iff.rfl (partialTrace_numbered_regroup e _).symm

theorem certified (H : Physical S) (m : (Pass).Local) (ending : (Pass).Closed)
    {Q : Placement α D Ω} (fit : Placement.Order (Physical.matrices Q) (P.cert.site 0) e.symm)
    (models : P.TerminalModel H m) (y : Tuple D' s → Y)
    (z : Tuple D' s → (B.schedule.withTerminal (terminalRegrouped (numberedRegroup e))).Tokens)
    (h : Observes W s M x (fun i a => (m.labels H i).symm (z a i)))
    (hx : ∀ a, A.schedule.available (x a)) (hy : ∀ a, B.schedule.available (y a))
    (hk : ∀ a, Option.Rel (Pass).initial (A.enter (x a)) (B.enter (y a)))
    (ht : ∀ a i, Option.Rel ((Pass).localRel i) (A.action i (x a)) (B.action i (y a))) :
    Checks (W.family H) (φ.comp (residueDomain ρ j).subtype) (residueRestrict ρ j) s
      (B.schedule.withTerminal (terminalRegrouped (numberedRegroup e))) y z := by
  apply certified_with_terminal H m (terminalRegrouped (numberedRegroup e)) x y z h hx hy hk ht
  have g := P.terminal_valid H m ending fit models h
  have eq (a : Tuple D' s) : Passage.lastLabel m H ((m.labels H (Fin.last A.schedule.steps)).symm (z a (Fin.last A.schedule.steps))) =
      B.schedule.key (Fin.last B.schedule.steps) (z a (Fin.last B.schedule.steps)) :=
    congrArg (B.schedule.key (Fin.last _)) ((m.labels H (Fin.last _)).apply_symm_apply _)
  simp only [eq] at g
  exact g

end SpinPassage
end Holant.Pauli.Route
