import Holant.ManyTurn
import Holant.Replicas

/-! Balance passes to synchronized replicas even when an edge matrix mixes replicas. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Gauge Matrix Invariant

variable {C D J : Type} [Fintype J]

def joint (t : J → Op C D) : Op C (J → D) :=
  Matrix.of fun x y => ∏ j, t j (fun a => x a j) (fun a => y a j)

def copies (J : Type) [Fintype J] (T : Op C D) := joint (fun _ : J => T)

variable [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype D]

theorem joint_mul (t r : J → Op C D) :
    joint (fun j => t j * r j) = joint t * joint r := by
  ext x y
  simp only [joint,of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Wiring.transpose C J D).symm _ _ fun _ => rfl

theorem pair_joint (t r : J → Op C D) :
    pair (joint t) (joint r) = ∏ j, pair (t j) (r j) := by
  simp only [pair,Fintype.prod_sum,joint,of_apply,star_prod,Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Wiring.transpose C J D) _ _ fun _ =>
    Fintype.sum_equiv (Wiring.transpose C J D) _ _ fun _ => rfl

variable [DecidableEq D]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq J] in
theorem product_delta (x y : J → D) :
    (1 : M (J → D)) x y = ∏ j, (1 : M D) (x j) (y j) := by
  simp only [Matrix.one_apply,Fintype.prod_ite_zero,Finset.prod_const_one,← funext_iff]

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq J] in
theorem product_single (u v x y : J → D) :
    single u v (1 : ℂ) x y = ∏ j, single (u j) (v j) (1 : ℂ) (x j) (y j) := by
  simp only [Matrix.single_apply,Fintype.prod_ite_zero,Finset.prod_const_one,
    forall_and,← funext_iff]

omit [Fintype D] [DecidableEq J] in
theorem slot_joint (a : C) (u v : J → D) :
    slot a (single u v (1 : ℂ)) =
      joint (fun j => slot a (single (u j) (v j) (1 : ℂ))) := by
  ext x y
  simp only [slot_apply,joint,of_apply,product_single,product_delta,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ.erase a)]

theorem balanced_joint (t : J → Op C D) (h : ∀ j, Balanced (t j)) :
    Balanced (joint t) := by
  apply of_units
  intro a i k
  have e {X : Type} [Fintype X] (T N : M X) :
      stress T N = 0 ↔ pair T (N*T) = pair T (T*N) := by
    simp only [stress,pair_eq,mul_sub,trace_sub,sub_eq_zero]
  rw [e,slot_joint,← joint_mul,← joint_mul,pair_joint,pair_joint]
  exact Finset.prod_congr rfl fun j _ => (e _ _).mp (h j a _)

theorem copies_balanced {T : Op C D} (h : Balanced T) : Balanced (copies J T) :=
  balanced_joint _ fun _ => h

end Holant.Many
