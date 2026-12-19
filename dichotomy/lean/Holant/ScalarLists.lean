import Holant.ScalarLattice
import Holant.ScalarRounding

/-! Positive lists with one common marginal constraint. Their differences
from the base list are precisely the relations needed for descent. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {X Y A : Type} [Fintype X] [Fintype Y] [AddCommGroup A]

namespace Incidence
variable (M : Incidence X Y)

abbrev integral (u : X → ℕ) : X → ℤ := fun x => u x

omit [Fintype Y] in
theorem lists {p : X → ℕ} (hp : ∀ i, 0 < p i) :
    ∃ (n : Option X → X → ℕ) (d : ℕ), 0 < d ∧ (∀ j i, 0 < n j i) ∧
      (∀ j, M (integral (n j)) = d • M (integral p)) ∧
      ∀ x, integral (n (some x)) - integral (n none) = relation M x := by
  let a := ∑ x, ∑ i, (relation M x i).natAbs
  let d := a+1
  let b := d • integral p
  have hb (i) : a < b i := by
    have e := Nat.le_mul_of_pos_right d (hp i)
    change (a:ℤ) < (d:ℕ) • (p i : ℤ)
    rw [nsmul_eq_mul]
    exact_mod_cast Nat.lt_of_succ_le e
  have hm (x i) : (relation M x i).natAbs ≤ a := by
    apply (single_le_sum (s := univ) (f := fun j => (relation M x j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    exact single_le_sum (f := fun z => ∑ j, (relation M z j).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  let t : Option X → X → ℤ := fun j => Option.elim j b (fun x => b + relation M x)
  have ht (j i) : 0 < t j i := by
    have h := hb i
    cases j with
    | none => exact lt_of_le_of_lt (Int.natCast_nonneg a) h
    | some x =>
      have h' := hm x i
      change 0 < b i + relation M x i
      omega
  let n (j : Option X) (i : X) := (t j i).toNat
  have hn (j) : integral (n j) = t j :=
    funext fun i => Int.toNat_of_nonneg (ht j i).le
  refine ⟨n,d,Nat.succ_pos _,fun j i => by have h := ht j i; unfold n; omega,fun j => ?_,fun x => ?_⟩
  · rw [hn]
    cases j with
    | none => exact map_nsmul M d _
    | some x =>
      change M (b + relation M x) = _
      rw [map_add,Incidence.exact,add_zero]
      exact map_nsmul M d _
  rw [hn,hn]
  exact add_sub_cancel_left _ _

end Incidence
end Holant.PhaseFlow
