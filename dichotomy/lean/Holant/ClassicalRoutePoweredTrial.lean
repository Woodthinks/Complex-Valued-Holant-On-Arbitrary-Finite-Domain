import Holant.ClassicalRouteTrial
import Holant.MachineRouteNativeTerminal

/-! The observed initial label and visits certify the route trial
with a terminal predicate on the native spin coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Channel Cook.Directed ClassicalSum Oracle.Routing Display
open scoped MatrixOrder ComplexOrder Kronecker Classical

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X Y σ I O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {D' : σ → Type} [∀ u, Fintype (D' u)] [Fintype I] [DecidableEq I]
  {s : I → σ} [CommRing O] [Field K] [DecidableEq K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K} {L : Passage S φ ρ A B}

theorem certified_with_terminal {W : Catalog S D'} {M : Menus L.cert}
    (H : Physical S) (m : L.Local) (wins : Oracle.Transfer.Key b d K → Bool)
    (x : Tuple D' s → X) (y : Tuple D' s → Y)
    (z : Tuple D' s → (B.schedule.withTerminal wins).Tokens)
    (h : Observes W s M x (fun i a => (m.labels H i).symm (z a i)))
    (hx : ∀ a, A.schedule.available (x a)) (hy : ∀ a, B.schedule.available (y a))
    (hk : ∀ a, Option.Rel L.initial (A.enter (x a)) (B.enter (y a)))
    (ht : ∀ a i, Option.Rel (L.localRel i) (A.action i (x a)) (B.action i (y a)))
    (terminal : ((W.family H).integral φ).Realizes ρ s
      {a | wins (B.schedule.key (Fin.last _) (z a (Fin.last _))) = true}) :
    Checks (W.family H) φ ρ s (B.schedule.withTerminal wins) y z := by
  constructor
  · have g := h.first H φ ρ
    refine Eq.mp (congrArg (((W.family H).integral φ).Realizes ρ s) ?_) g
    ext a
    simp only [Set.mem_ofPred_eq]
    erw [m.start H (hx a) (hy a) (hk a),Equiv.apply_symm_apply]
    rfl
  · intro i
    have g := h.next H φ ρ i
    refine Eq.mp (congrArg (((W.family H).integral φ).Realizes ρ s) ?_) g
    ext a
    simp only [Set.mem_ofPred_eq]
    erw [m.next H (hx a) (hy a) i (ht a i),Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    rfl
  · exact terminal

end Holant.Pauli.Route
