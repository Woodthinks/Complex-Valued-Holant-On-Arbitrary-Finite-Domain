import Holant.MachineSamples

/-!
# Bit-level reconstruction with unidentified bad characteristics

Given an upper bound k on corrupt primes, form 2k+1 disjoint batches
of h+2 primes each for a target of absolute value at most 2^h. At most
k batches can be corrupted. The exceptional set is a witness in the
correctness proof only. The executable computation uses only h and k.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.CRT
open scoped Classical

def Reliable (a : ℕ → ℕ) (z : ℤ) (k : ℕ) : Prop :=
  ∃ bad : Finset ℕ, bad.card ≤ k ∧
    ∀ p : ℕ, p.Prime → p ∉ bad → z ≡ (a p : ℤ) [ZMOD (p : ℤ)]

theorem robust (h k : ℕ) (a : ℕ → ℕ) (z : ℤ) (small : z.natAbs ≤ 2^h)
    (ok : Reliable a z k) :
    Majority.winner (sample h k a) k = (z + (↑(2^h : ℕ) : ℤ)).toNat := by
  obtain ⟨bad,few,agree⟩ := ok
  apply Majority.recover _ _ rfl
  let u := (z + (↑(2^h : ℕ) : ℤ)).toNat
  let failed := Finset.univ.filter (fun i => sample h k a i ≠ u)
  have miss (i : failed) : ∃ j, prime h k i.val j ∈ bad := by
    by_contra! e
    exact (Finset.mem_filter.mp i.property).2
      (sample_correct h k a z small i.val (fun j => agree _ (is_prime h k _ _) (e j)))
  choose f hf using miss
  let witness := fun i : failed => (⟨prime h k i.val (f i),hf i⟩ : bad)
  have injective : Function.Injective witness := by
    intro i j e
    exact Subtype.ext (separate (congrArg Subtype.val e)).1
  have card := Fintype.card_le_of_injective witness injective
  rw [Fintype.card_coe,Fintype.card_coe] at card
  exact card.trans few

abbrev Prime := {p : ℕ // p.Prime}

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {h k : X → ℕ} {a : X → ℕ → ℕ} {z : X → ℤ}

def atPrime (enc : X → Word) (v : X × Prime) :=
  Encoding.push (enc v.1) (Encoding.unary v.2.val)

theorem pipeline (hh : Unary ε ok enc h) (hk : Unary ε ok enc k)
    (ha : Binary ε ok (atPrime enc) (fun v => a v.1 v.2.val)) :
    Binary ε ok enc (fun x => Majority.winner (sample (h x) (k x) (a x)) (k x)) := by
  let b := fun x => batches (k x)
  let n := fun y : Range b => width (h y.1)
  let p := fun (y : Range b) => prime (h y.1) (k y.1) y.2
  have hb : Unary ε ok enc b := ((Unary.const _ 2).mul hk).add (.const _ 1)
  have hn : Unary ε ok (atIndex enc b) n := (hh.add (.const _ 2)).atBase b
  have hi := (Unary.index (ε := ε) (ok := ok) enc b).atBase n
  have hj := Unary.index (ε := ε) (ok := ok) (atIndex enc b) n
  have hp : Unary ε ok (atIndex (atIndex enc b) n) (fun y => p y.1 y.2) :=
    (hj.add ((hn.atBase n).mul hi)).nthPrime
  have t : Binary ε ok (atIndex (atIndex enc b) n) (fun y => a y.1.1 (p y.1 y.2)) :=
    ha.read (fun y : Range n => (y.1.1,⟨p y.1 y.2,is_prime _ _ _ _⟩))
      (((Builds.base enc b).atBase n).field hp)
  have r := (Binary.const _ 2).pow (hh.atBase b)
  apply Majority.program (a := fun x => sample (h x) (k x) (a x)) hb hk
  exact program (p := p) (a := fun y j => a y.1 (p y j)) hn r hp t

theorem recover (hh : Unary ε ok enc h) (hk : Unary ε ok enc k)
    (ha : Binary ε ok (atPrime enc) (fun v => a v.1 v.2.val))
    (small : ∀ x, (z x).natAbs ≤ 2^(h x))
    (correct : ∀ x, Reliable (a x) (z x) (k x)) : Signed ε ok enc z := by
  apply Signed.balance (pipeline (a := a) hh hk ha) ((Binary.const _ 2).pow hh)
  intro x
  rw [robust _ _ _ _ (small x) (correct x),Int.toNat_of_nonneg (by have := small x; omega)]
  exact (add_sub_cancel_right _ _).symm

end Holant.Oracle.CRT
