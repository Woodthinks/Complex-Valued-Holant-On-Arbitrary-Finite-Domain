import Holant.ClassicalRouteCheck
import Holant.MachineRoutePanel

/-!
# Classical certificates for all tests of a routed instance

One family serves the physical coordinates, all prefix labels, and
the other coordinates of the instance. The equivalence used to read
the auxiliary labels may depend on the prefix. Only the terminal
step uses positivity of the characteristic and finiteness of the
residue field.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum Oracle.Routing
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Display

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D X Y σ I O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {D' : σ → Type} [∀ u, Fintype (D' u)] [Fintype I] [DecidableEq I]
  {s : I → σ} [CommRing O] [Field K] [DecidableEq K] [Fintype K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K} {L : Passage S φ ρ A B}

structure Checks (C : Family D') (φ : O →+* ℂ) (ρ : O →+* K) (s : I → σ)
    (T : Test Y) (y : Tuple D' s → Y) (z : Tuple D' s → T.Tokens) : Prop where
  first : (C.integral φ).Realizes ρ s {a | T.start (y a) (z a 0) = true}
  next : ∀ i, (C.integral φ).Realizes ρ s
    {a | T.transition i (y a) (z a i.castSucc) (z a i.succ) = true}
  last : (C.integral φ).Realizes ρ s {a | T.terminal (z a (Fin.last T.steps)) = true}

theorem certified {W : Catalog S D'} {M : Menus L.cert}
    (H : Physical S) (m : L.Local) (e : L.Closed)
    (x : Tuple D' s → X) (y : Tuple D' s → Y)
    (z : Tuple D' s → B.schedule.run.test.Tokens)
    (h : Observes W s M x (fun i a => (m.labels H i).symm (z a i)))
    (hx : ∀ a, A.schedule.available (x a)) (hy : ∀ a, B.schedule.available (y a))
    (hk : ∀ a, Option.Rel L.initial (A.enter (x a)) (B.enter (y a)))
    (ht : ∀ a i, Option.Rel (L.localRel i) (A.action i (x a)) (B.action i (y a))) :
    Checks (W.family H) φ ρ s B.schedule.run.test y z := by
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
  have g := Passage.terminal_valid m H h e
  refine Eq.mp (congrArg (((W.family H).integral φ).Realizes ρ s) ?_) g
  ext a
  simp only [Set.mem_ofPred_eq,Passage.lastLabel]
  erw [Equiv.apply_symm_apply]
  rfl

variable {w : ℕ}

abbrev sorts (P : Panel w) := Layout.sorts P.U.sort P.V.sort P.W.sort

omit [DecidableEq K] [Fintype K] in
theorem all (P : Panel w) {C : Family P.D} (base : P.row)
    (h : ∀ j, Checks C φ ρ (sorts P) (P.batch.trial j) P.physical (fun y => P.aux y j)) :
    ∀ q, (C.integral φ).Realizes ρ (sorts P) (P.constraint base q).rel := by
  rintro ⟨j,_|i|_⟩
  · exact (h j).first
  · exact (h j).next i
  exact (h j).last

end Route

end Holant.Pauli

