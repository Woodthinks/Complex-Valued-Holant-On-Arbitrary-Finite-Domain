import Holant.MachineBits

/-! Recovering a natural-number value from the exact coordinate oracle.
The zeroth power of the fixed primitive element is one. Thus an integer
answer is supported on its zeroth coordinate with denominator one.
-/

set_option autoImplicit false
noncomputable section
namespace Holant
open Oracle

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

namespace Coordinates

theorem output_of_nat (G : Instance F) (n : ℕ) (h : partition G = (n : ℂ))
    (j : Fin (dim F)) :
    output G j = if j.val = 0 then (n : ℚ) else 0 := by
  let a : Fin (dim F) → ℚ := fun i => if i.val = 0 then (n : ℚ) else 0
  have ha : a = output G := by
    apply (decode_eq_iff G a).mp
    let z : Fin (dim F) := ⟨0,(powers F).dim_pos⟩
    rw [h,decode_eq_sum,Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
    · simp [a,z]
    · intro i _ hi
      have e : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [a,e]
  exact congrFun ha.symm j

end Coordinates

namespace Encoding

theorem head_coordinate {k : ℕ} (a : Fin k → ℚ) (hk : 0 < k) :
    ∃ tail, answer a = push (rational (a ⟨0,hk⟩)) tail := by
  cases k with
  | zero => exact (Nat.lt_irrefl _ hk).elim
  | succ k =>
    rw [answer,vector,List.ofFn_succ,pack]
    exact ⟨_,rfl⟩

theorem natural_result (G : Instance F) (n : ℕ) (h : partition G = (n : ℂ)) :
    ∃ tail, target G = push (push (false :: n.bits) (Nat.bits 1)) tail := by
  obtain ⟨tail,e⟩ := head_coordinate (Coordinates.output G) (Coordinates.powers F).dim_pos
  refine ⟨tail,?_⟩
  rw [target,e,Coordinates.output_of_nat G n h]
  simp [rational,integer]

end Encoding

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

theorem Oracle.Builds.natural {g : X → Instance F} {n : X → ℕ}
    (h : Builds ε ok enc (fun x => Encoding.target (g x)))
    (hv : ∀ x, partition (g x) = (n x : ℂ)) :
    Builds ε ok enc (fun x => (n x).bits) := by
  choose tail ht using fun x => Encoding.natural_result (g x) (n x) (hv x)
  exact (h.congr ht).fst.fst.drop (.const _ 1)

end Holant
