import Holant.ScalarRouteLineTable
import Holant.ClassicalRouteObservations

/-! Pointwise products of the packet actions on each wire. The label
register is shared between all positions in the list. The resulting
trace is a single observable in the original catalogue. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli.Display
open Matrix Channel Cook.Directed Conditional Change Assembly ClassicalSum
open scoped Classical Kronecker
attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D I X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : Placement C D X} {R : Placement C D Y} {E : I → Op X}
  (H : Physical S) (h : Code S P E)

include H h in
theorem Code.controlled_list {T : Type} (M : T → I → Op Y)
    (each : ∀ t,(P.pair R).Allows S (Register.control E (M t))) (ts : List T) :
    (P.pair R).Allows S (Register.control E (fun i => (ts.map fun t => M t i).prod)) := by
  induction ts with
  | nil =>
    have gate := (h.one H).pair (Placement.allows_one H.identity H.ports (P := R))
    rw [Display.diag_one] at gate
    have eq : Register.control E (fun _ => (1 : Op Y)) = (∑ i,E i) ⊗ₖ 1 := by
      ext ⟨a,x⟩ ⟨b,y⟩
      simp [Register.control,Matrix.sum_apply,Finset.sum_mul]
    simpa only [List.map_nil,List.prod_nil,eq] using gate
  | cons t ts ih =>
    have gate := (each t).mul ih
    rw [h.sectors.mul] at gate
    exact gate

variable {W : Type} [Fintype W] [DecidableEq W] (Q : W → Placement C D D)
  {J : W → Type} [∀ e,Fintype (J e)] (M : ∀ e,J e → Op (D × D))
  (line : ∀ e,Code S (Pauli.Physical.matrices (Q e)) (M e))

include H h line in
theorem Code.controlled_wire_family (x : I → ∀ e,J e)
    (read : ∀ e,Reads S P E (Pauli.Physical.matrices (Q e)) (M e) (fun i => x i e)) :
    (P.pair (arena fun e => Pauli.Physical.matrices (Q e))).Allows S
      (Register.control E (fun i => kron fun e => Placement.wireAction (M e (x i e)))) := by
  let B : Catalog S J := {
    A := fun _ => D × D
    P := fun e => Pauli.Physical.matrices (Q e)
    E := M
    code := line }
  let R := fun e => Pauli.Physical.matrices (Q e)
  have all : Reads S P E (arena R) (family M) x :=
    Reads.tuple H h B id x read
  have target : Code S (arena R) (family M) :=
    ⟨family_sectors (fun e => (line e).sectors),copied_family H (fun e => (line e).copy)⟩
  have gate : ((arena R).pair (arena R)).Allows S
      (Register.control (family M) (family (fun e j => Placement.wireAction (M e j)))) :=
    controlled_family H (fun e => Placement.Allows.wire_control (Q e) _ (line e).copy)
  exact Reads.control (R := arena R) (U := family fun e j => Placement.wireAction (M e j))
    H target all gate

variable {σ F : Type} [Fintype F] [DecidableEq F] {L : σ → Type} [∀ s,Fintype (L s)]
  (A : Catalog S L) (s : F → σ)

omit [DecidableEq Y] in
theorem Catalog.controlled_trace (H : Physical S) (M : Tuple L s → Op Y) (N : Op Y)
    (gate : ((A.place s).pair R).Allows S (Register.control (A.sectors s) M))
    (available : R.Allows S N) :
    (A.family H).has s (fun x => trace (M x * N)) := by
  have one : (A.place s).Allows S 1 := Placement.allows_one H.identity H.ports
  have closed := (gate.mul (one.pair available)).left
  rw [Register.control,Matrix.sum_mul,left_sum] at closed
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,left_tensor] at closed
  exact A.shown H closed

theorem Catalog.packet_product_trace (H : Physical S) {T : Type}
    {Z : T → W → Type} [∀ t e,Fintype (Z t e)]
    (B : ∀ t e,Z t e → Op (D × D))
    (code : ∀ t e,Code S (Pauli.Physical.matrices (Q e)) (B t e))
    (choice : Tuple L s → ∀ t e,Z t e)
    (read : ∀ t e,Reads S (A.place s) (A.sectors s)
      (Pauli.Physical.matrices (Q e)) (B t e) (fun x => choice x t e))
    (N : Op (W → D × D))
    (available : (arena (fun e => Pauli.Physical.matrices (Q e))).Allows S N)
    (ts : List T) :
    (A.family H).has s (fun x =>
      trace ((ts.map fun t => kron fun e => Placement.wireAction (B t e (choice x t e))).prod * N)) := by
  apply A.controlled_trace s H _ N _ available
  exact Code.controlled_list H (A.joint H s)
    (fun t x => kron fun e => Placement.wireAction (B t e (choice x t e)))
    (fun t => Code.controlled_wire_family H (A.joint H s) Q (B t) (code t)
      (fun x => choice x t) (read t)) ts

end Holant.Pauli.Display
