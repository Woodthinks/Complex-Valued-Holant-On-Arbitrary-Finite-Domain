import Holant.ChannelFlagSeparation
import Holant.ChannelFlagPack
import Holant.ManyTensor

/-!
# Operator and packed coordinates

The operator of the input graph is the packed tensor with the two
orientations displayed as row and column indices. Continuous orbit
limits of complex operators satisfy every packed orbit relation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Many Invariant MvPolynomial

def pairOf : Word C D ≃ (C → D) × (C → D) where
  toFun x := (fun c => x (c,false),fun c => x (c,true))
  invFun p e := if e.2 then p.2 e.1 else p.1 e.1
  left_inv x := by funext e; rcases e with ⟨_,_|_⟩ <;> rfl
  right_inv p := rfl

def ofOperator (T : Many.Op C D) : Tensor ℂ C D :=
  fun x => T (pairOf x).1 (pairOf x).2

omit [DecidableEq C] in
theorem ofOperator_kernel (g : Many.Group C D) (x : Word C D) (y : (C → D) × (C → D)) :
    kernel g x (pairOf.symm y) =
      stack (fun i => (g i).val) (pairOf x).1 y.1 * stack (fun i => (g i).inv) y.2 (pairOf x).2 := by
  simp only [kernel,Fintype.prod_prod_type,Fintype.prod_bool,Fiber.entry,pairOf,Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk,ite_true,Bool.false_eq_true,ite_false,stack,Matrix.of_apply,prod_mul_distrib,mul_comm]

theorem ofOperator_act (g : Many.Group C D) (T : Many.Op C D) :
    ofOperator (Many.act g T) = Packed.act g (ofOperator T) := by
  funext x
  rw [ofOperator,Packed.act,← pairOf.symm.sum_comp,Fintype.sum_prod_type]
  simp only [Many.act,Matrix.mul_apply,Finset.sum_mul,ofOperator_kernel,
    ofOperator,Equiv.apply_symm_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem ofOperator_tensor {W : Type} {I : W → Type} [Fintype W]
    (pin : (Σ v, I v) ≃ C × Bool) (f : Physical.Input ℂ D I) :
    ofOperator (Many.Local.tensor pin f) = Physical.pack pin f := by
  funext x
  refine prod_congr rfl fun v _ => congrArg (f v) ?_
  funext i
  have h (a : C × Bool) : (if a.2 then (pairOf x).2 a.1 else (pairOf x).1 a.1) = x a := by
    rcases a with ⟨_,_|_⟩ <;> rfl
  exact h (pin ⟨v,i⟩)

omit [Fintype C] [DecidableEq C] in
theorem ofOperator_network {F : Alphabet D} (G : Instance F) :
    ofOperator (network G) = Physical.pack (ends G) (fun v => F.table (G.graph.label v)) := by
  rw [← ofOperator_tensor]
  exact congrArg ofOperator (Matrix.ext fun x y => network_entry G x y)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem ofOperator_continuous (p : MvPolynomial (Word C D) ℂ) :
    Continuous (fun T : Many.Op C D => eval (ofOperator T) p) := by
  induction p using MvPolynomial.induction_on with
  | C b => simpa using (continuous_const (X := Many.Op C D) (y := b))
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | mul_X p x hp =>
    have h : Continuous (fun T : Many.Op C D => ofOperator T x) :=
      continuous_id'.matrix_elem _ _
    simpa only [map_mul,eval_X] using! hp.mul h

theorem equations_limit {T U : Many.Op C D} (h : U ∈ closure (Many.orbit T))
    (p : MvPolynomial (Word C D) ℂ) (hp : equations (ofOperator T) p) :
    eval (ofOperator U) p = 0 := by
  apply closure_minimal (s := Many.orbit T) _
    (isClosed_eq (ofOperator_continuous p) (continuous_const (y := 0))) h
  rintro _ ⟨g,rfl⟩
  exact (congrArg (fun x => eval x p) (ofOperator_act g T)).trans (hp g)


end Packed

end Holant.Channel.Filtration