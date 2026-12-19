import Holant.MachineRouteJointSlotVisits
import Holant.MachineRouteCarrierTrace
import Holant.MachineRouteTerminalModel

/-! The rectangular frames cancel before taking the terminal trace.
The primal coefficients multiply in route order and the reciprocal
coefficients multiply in reverse route order. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift

open Matrix Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A B K : Type} [Fintype X] [Fintype A] [Fintype B] [Field K]
  {P Q : Matrix X X K} (s : SlotLift P A) (t : SlotLift Q B)

theorem double_bridge (M : Matrix A B K) (N : Matrix B A K) :
    C (s.bridge t M N) (t.bridge s N M) =
      between s.U s.V * between (between M N) (between N M) * between t.V t.U := by
  change between (s.U * between M N * t.V) (t.U * between N M * s.V) = _
  rw [between_mul,between_mul,Matrix.mul_assoc t.U]

omit [Fintype X] [Fintype B] in
private theorem double_prod (l : List (Matrix A A K × Matrix A A K)) :
    (l.map fun z => C (C z.1 z.2) (C z.2 z.1)).prod =
      C (C (l.map Prod.fst).prod (l.map Prod.snd).reverse.prod)
        (C (l.map Prod.snd).reverse.prod (l.map Prod.fst).prod) := by
  induction l with
  | nil => simp only [List.map_nil,List.reverse_nil,List.prod_nil,Pauli.Route.Coordinates.C_ident]
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.prod_append,List.prod_nil,Matrix.mul_one,ih,C_mul_C]

omit [Fintype X] [Fintype B] in
theorem prod_reciprocal (l : List (Matrix A A K × Matrix A A K))
    (h : ∀ z ∈ l,z.1 * z.2 = 1 ∧ z.2 * z.1 = 1) :
    (l.map Prod.fst).prod * (l.map Prod.snd).reverse.prod = 1 ∧
      (l.map Prod.snd).reverse.prod * (l.map Prod.fst).prod = 1 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p List.mem_cons_self
    obtain ⟨left,right⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons,List.prod_cons,List.reverse_cons,List.prod_append,List.prod_nil,Matrix.mul_one]
    constructor
    · rw [Matrix.mul_assoc p.1,← Matrix.mul_assoc (l.map Prod.fst).prod,left,Matrix.one_mul,hp.1]
    · rw [Matrix.mul_assoc (l.map Prod.snd).reverse.prod,← Matrix.mul_assoc p.2,hp.2,Matrix.one_mul,right]

omit [Fintype B] in
theorem closed_pure_boxes {n : ℕ} (P₀ : Fin (n+1) → Matrix X X K)
    (frame : ∀ i,SlotLift (P₀ i) A) (M N : Fin (n+1) → Matrix A A K) :
    let B₀ := (List.ofFn M).prod
    let D₀ := (List.ofFn N).reverse.prod
    (List.ofFn fun i =>
      C ((frame i).bridge (frame (finRotate _ i)) (M i) (N i))
        ((frame (finRotate _ i)).bridge (frame i) (N i) (M i))).prod =
      C ((frame 0).bridge (frame 0) B₀ D₀) ((frame 0).bridge (frame 0) D₀ B₀) := by
  let U (i : Fin (n+1)) := between (frame i).U (frame i).V
  let V (i : Fin (n+1)) := between (frame i).V (frame i).U
  let F (i : Fin (n+1)) := C (C (M i) (N i)) (C (N i) (M i))
  have f (i : Fin (n+1)) : V i * U i * F i = F i := by
    change between (frame i).V (frame i).U * between (frame i).U (frame i).V * F i = F i
    rw [between_reciprocal _ _ (frame i).inverse,Matrix.one_mul]
  have eq := Oracle.Transfer.framed_cycle_product F U V f
  simp only [double_bridge]
  change (List.ofFn fun i => U i * F i * V (finRotate _ i)).prod =
    U 0 * C (C (List.ofFn M).prod (List.ofFn N).reverse.prod)
      (C (List.ofFn N).reverse.prod (List.ofFn M).prod) * V 0
  rw [eq]
  have product := double_prod (List.ofFn fun i => (M i,N i))
  simp only [List.map_ofFn] at product
  exact congrArg (fun W => U 0 * W * V 0) product

omit [Fintype B] in
theorem closed_pure_boxes_anchored {n : ℕ} (P₀ : Fin (n+1) → Matrix X X K)
    (frame : ∀ i,SlotLift (P₀ i) A) (M N : Fin (n+1) → Matrix A A K) :
    let B₀ := (List.ofFn M).prod
    let D₀ := (List.ofFn N).reverse.prod
    Y (P₀ 0) * (List.ofFn fun i =>
      C ((frame i).bridge (frame (finRotate _ i)) (M i) (N i))
        ((frame (finRotate _ i)).bridge (frame i) (N i) (M i))).prod =
      C ((frame 0).bridge (frame 0) B₀ D₀) ((frame 0).bridge (frame 0) D₀ B₀) := by
  dsimp only
  rw [closed_pure_boxes,C_mul_C]
  have left (B C : Matrix A A K) : P₀ 0 * (frame 0).bridge (frame 0) B C =
      (frame 0).bridge (frame 0) B C := by
    conv => lhs; lhs; rw [← (frame 0).project]
    unfold bridge
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (frame 0).V (frame 0).U,(frame 0).inverse,Matrix.one_mul]
  have right (B C : Matrix A A K) : (frame 0).bridge (frame 0) B C * P₀ 0 =
      (frame 0).bridge (frame 0) B C := by
    conv => lhs; rhs; rw [← (frame 0).project]
    unfold bridge
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (frame 0).V (frame 0).U,(frame 0).inverse,Matrix.one_mul]
  rw [left,right]

end Holant.Oracle.Transfer.SlotLift
