import Holant.MachineCRT
import Holant.MachinePrime
import Holant.MachineMajority
import Holant.MachineInteger

/-! Enumerating mutually disjoint blocks of small primes. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.CRT

variable {X : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {n r : X → ℕ} {p a : (x : X) → Fin (n x) → ℕ}

theorem program (hn : Unary ε ok enc n) (hr : Binary ε ok enc r)
    (hp : Unary ε ok (atIndex enc n) (fun y => p y.1 y.2))
    (ha : Binary ε ok (atIndex enc n) (fun y => a y.1 y.2)) :
    Binary ε ok enc (fun x => candidate (p x) (a x) (r x)) := by
  have m : Binary ε ok enc (fun x => modulus (p x)) := Binary.product p hn hp.binary
  have t : Binary ε ok (atIndex enc n) (fun y => select (p y.1) y.2) :=
    ((m.read Sigma.fst (Builds.base enc n)).div hp.binary).pow (hp.sub (.const _ 1))
  have u := (ha.add (hr.read Sigma.fst (Builds.base enc n))).mul t
  exact (Binary.sum (fun x j => (a x j + r x) * select (p x) j) hn u).mod m

def batches (k : ℕ) := 2*k+1

def width (h : ℕ) := h+2

def prime (h k : ℕ) (i : Fin (batches k)) (j : Fin (width h)) :=
  Nat.nth Nat.Prime (finProdFinEquiv (i,j)).val

theorem is_prime (h k : ℕ) (i : Fin (batches k)) (j : Fin (width h)) :
    (prime h k i j).Prime := Nat.prime_nth_prime _

theorem separate {h k : ℕ} {i m : Fin (batches k)} {j l : Fin (width h)}
    (e : prime h k i j = prime h k m l) : i = m ∧ j = l := by
  have t := congrArg Nat.primeCounting' e
  simp only [prime,Nat.primeCounting'_nth_eq] at t
  exact Prod.mk.inj (finProdFinEquiv.injective (Fin.ext t))

def sample (h k : ℕ) (a : ℕ → ℕ) (i : Fin (batches k)) :=
  candidate (prime h k i) (fun j => a (prime h k i j)) (2^h)

theorem sample_correct (h k : ℕ) (a : ℕ → ℕ) (z : ℤ) (small : z.natAbs ≤ 2^h)
    (i : Fin (batches k))
    (agree : ∀ j, z ≡ (a (prime h k i j) : ℤ) [ZMOD (prime h k i j : ℤ)]) :
    sample h k a i = (z + (↑(2^h : ℕ) : ℤ)).toNat := by
  apply correct _ _ (is_prime h k i) (fun _ _ e => (separate e).2) _ z small _ agree
  unfold width
  rw [pow_add]
  have pos : 0 < 2^h := by positivity
  omega

end Holant.Oracle.CRT
