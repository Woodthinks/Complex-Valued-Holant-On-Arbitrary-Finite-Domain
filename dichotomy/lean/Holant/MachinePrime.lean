import Holant.MachineOrbitIndex
import Holant.Reconstruction

/-!
# Prime indexing in unary

We use trial division for primality. Chebyshev's estimate gives a
quadratic bound for enumerating the first m primes. No list of good
or bad primes is hardwired into the machine.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Unary

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {p : X → ℕ}

theorem prime (h : Unary ε ok enc p) : Known ε ok enc (fun x => (p x).Prime) := by
  have i := Unary.index (ε := ε) (ok := ok) enc p
  have d := (h.atBase p).mod i
  have test := (Unary.const _ 2).le h
  have good : Known ε ok enc (fun x => ∀ j : Fin (p x), 2 ≤ j.val → ¬j.val ∣ p x) :=
    Known.allFin (fun x j => 2 ≤ j.val → ¬j.val ∣ p x) h
      (((Unary.const _ 2).le i).imp (d.zero.iff (fun _ => Nat.dvd_iff_mod_eq_zero.symm)).not)
  apply (test.and good).iff
  intro x
  rw [Nat.prime_def_lt']
  exact and_congr_right fun _ => ⟨fun g m hm lt => g ⟨m,lt⟩ hm,fun g m hm => g m.val hm m.isLt⟩

theorem primeCount (h : Unary ε ok enc p) : Unary ε ok enc (fun x => (p x).primeCounting') := by
  apply (Unary.sum (fun x i => if i.val.Prime then 1 else 0) h
    ((Unary.index enc p).prime.choose (.const _ 1) (.const _ 0))).cong
  intro x
  rw [Nat.primeCounting',Nat.count_eq_card_filter_range]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i.Prime then (1 : ℕ) else 0)]
  simp

def sieveBound (n : ℕ) := (2 * (n+1+1))^2 + 1

theorem sieve_nth (n : ℕ) : Nat.nth Nat.Prime n < sieveBound n := by
  have h := Reconstruction.enough_primes (n+1)
  rw [Nat.primesLE_card_eq_primeCounting] at h
  exact Nat.nth_lt_of_lt_count h

theorem nthPrime (h : Unary ε ok enc p) :
    Unary ε ok enc (fun x => Nat.nth Nat.Prime (p x)) := by
  let n := fun x => sieveBound (p x)
  have k : Unary ε ok enc n :=
    (((Unary.const enc 2).mul ((h.add (.const _ 1)).add (.const _ 1))).pow 2).add (.const _ 1)
  have i := Unary.index (ε := ε) (ok := ok) enc n
  let test := fun x (j : Fin (n x)) => j.val.Prime ∧ Nat.primeCounting' j.val = p x
  have good : Known ε ok (atIndex enc n) (fun y => test y.1 y.2) :=
    i.prime.and (i.primeCount.eq (h.atBase n))
  apply (Unary.sum (fun x j => if test x j then j.val else 0) k
    (good.choose i (.const _ 0))).cong
  intro x
  let q : Fin (n x) := ⟨_,sieve_nth (p x)⟩
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ q)]
  · exact ite_eq_left ⟨Nat.prime_nth_prime _,Nat.primeCounting'_nth_eq _⟩
  · intro j _ hj
    apply ite_eq_right
    intro e
    apply hj
    exact Fin.ext ((Nat.nth_count e.1).symm.trans (congrArg (Nat.nth Nat.Prime) e.2))

end Holant.Oracle.Unary
