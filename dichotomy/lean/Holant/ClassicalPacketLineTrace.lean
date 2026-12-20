import Holant.ClassicalPacketLineProduct
import Holant.ClassicalTerminalIdentityLines

/-! Exact evaluation of a list of packet actions. Every line weight
appears once per physical slot, including the identity slots. These
same weights cancel in a ratio with the identity measurement. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

namespace Holant.Many.Local
open Matrix Channel Pauli Pauli.Conditional Pauli.Display Pauli.Change Pauli.Assembly Cook.Directed
open scoped Classical Kronecker

variable {D W E T : Type} {I : W → Type} [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  [Fintype D] [DecidableEq D]
  (pin : (Σ v,I v) ≃ E × Bool) (f : ∀ v,(I v → D) → ℂ)

def packetExpectation (M : E → Channel.Op D) (v : W) : ℂ :=
  ∑ x : I v → D, ∑ y : I v → D, star (f v x) * f v y *
    ∏ i : I v, let e := (pin ⟨v,i⟩).1
      if (pin ⟨v,i⟩).2 then star (M e (x i) (y i)) else M e (x i) (y i)

def packetTrace (B : T → E → Channel.Op (D × D)) (ts : List T) : ℂ :=
  trace ((ts.map fun t => kron fun e => Placement.wireAction (B t e)).prod * wireDensity pin f)

omit [DecidableEq D] [DecidableEq E] [Fintype D] in
theorem packet_action_scale (B : E → Channel.Op (D × D)) (w : E → ℂ) :
    (kron fun e => Placement.wireAction (w e • B e)) =
      (∏ e,w e) • kron (fun e => Placement.wireAction (B e)) := by
  ext x y
  change (∏ e,w e * Placement.wireAction (B e) (x e) (y e)) = _
  rw [Finset.prod_mul_distrib]
  rfl

omit [DecidableEq D] in
theorem packet_action_mul (M N : E → Channel.Op D) :
    (kron fun e => Placement.wireAction (Channel.outer (M e))) *
      (kron fun e => Placement.wireAction (Channel.outer (N e))) =
    (kron fun e => Placement.wireAction (Channel.outer (M e * N e))) := by
  rw [kron_mul]
  change kron (fun e => paired (M e) (M e) * paired (N e) (N e)) = _
  simp only [paired_mul]
  rfl

theorem packet_action_prod (M : T → E → Channel.Op D) (w : T → E → ℂ) (ts : List T) :
    (ts.map fun t => kron fun e => Placement.wireAction (w t e • Channel.outer (M t e))).prod =
      (ts.map fun t => ∏ e,w t e).prod •
        kron (fun e => Placement.wireAction (Channel.outer (ts.map fun t => M t e).prod)) := by
  induction ts with
  | nil =>
    have unit : Placement.wireAction (Channel.outer (1 : Channel.Op D)) = 1 := by
      change paired (1 : Channel.Op D) 1 = 1
      rw [paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one]
    simp only [List.map_nil,List.prod_nil,one_smul,unit,kron_one]
  | cons t ts ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    rw [packet_action_scale (fun e => Channel.outer (M t e)) (w t),Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,packet_action_mul]

theorem packetTrace_formula (B : T → E → Channel.Op (D × D)) (ts : List T)
    (M : T → E → Channel.Op D) (w : T → E → ℂ)
    (form : ∀ t e,B t e = w t e • Channel.outer (M t e)) :
    packetTrace pin f B ts = (ts.map fun t => ∏ e,w t e).prod *
      ∏ v, packetExpectation pin f (fun e => (ts.map fun t => M t e).prod) v := by
  unfold packetTrace
  simp_rw [form]
  rw [packet_action_prod,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,wire_expectation]
  rfl

theorem packetTrace_div (B R : T → E → Channel.Op (D × D)) (ts : List T)
    (M N : T → E → Channel.Op D) (w : T → E → ℂ)
    (num : ∀ t e,B t e = w t e • Channel.outer (M t e))
    (den : ∀ t e,R t e = w t e • Channel.outer (N t e))
    (live : ∀ t e,w t e ≠ 0) :
    packetTrace pin f B ts / packetTrace pin f R ts =
      ∏ v, packetExpectation pin f (fun e => (ts.map fun t => M t e).prod) v /
        packetExpectation pin f (fun e => (ts.map fun t => N t e).prod) v := by
  have nz : (ts.map fun t => ∏ e,w t e).prod ≠ 0 := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ => live t e) ih
  rw [packetTrace_formula pin f B ts M w num,packetTrace_formula pin f R ts N w den,
    mul_div_mul_left _ _ nz,Finset.prod_div_distrib]

end Holant.Many.Local
