import Holant.MachineInteger

/-! Euclid's algorithm, clocked by twice the bit length of the
second argument, with an explicit invariant on the work space. -/

set_option autoImplicit false
namespace Holant.Oracle
open Encoding

namespace Euclid

def step (p : ℕ × ℕ) := if p.2 = 0 then p else (p.2,p.1 % p.2)

def run (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,b)
  | n+1 => step (run a b n)

theorem gcd_step (p : ℕ × ℕ) : (step p).1.gcd (step p).2 = p.1.gcd p.2 := by
  unfold step
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm p.1, Nat.gcd_rec p.2 p.1, Nat.gcd_comm (p.1 % p.2)]

theorem decrease (p : ℕ × ℕ) : 2 * (step (step p)).2 ≤ p.2 := by
  by_cases b : p.2 = 0
  · simp [step,b]
  let r := p.1 % p.2
  have e : step p = (p.2,r) := ite_eq_right b
  rw [e]
  by_cases z : r = 0
  · simp [step,z]
  have lt : r < p.2 := Nat.mod_lt _ (Nat.pos_of_ne_zero b)
  have pos := Nat.div_pos lt.le (Nat.pos_of_ne_zero z)
  have modlt := Nat.mod_lt p.2 (Nat.pos_of_ne_zero z)
  have m := Nat.mod_add_div p.2 r
  have less : r ≤ r * (p.2 / r) := Nat.le_mul_of_pos_right _ pos
  rw [step,ite_eq_right (show (p.2,r).2 ≠ 0 from z)]
  change 2*(p.2 % r) ≤ p.2
  omega

theorem half (a b n : ℕ) : 2^n * (run a b (2*n)).2 ≤ b := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ 2 n,mul_assoc]
    exact (Nat.mul_le_mul_left _ (decrease (run a b (2*n)))).trans ih

theorem stable (a b n : ℕ) : (run a b n).1.gcd (run a b n).2 = a.gcd b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,gcd_step,ih]

theorem result (a b : ℕ) : (run a b (2*b.bits.length)).1 = a.gcd b := by
  have z : (run a b (2*b.bits.length)).2 = 0 := by
    by_contra ne
    have h := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ne)).trans (half a b b.bits.length)
    have lt : b < 2^b.bits.length := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mp le_rfl
    exact lt.not_ge h
  simpa [z] using stable a b (2*b.bits.length)

theorem bound (a b n : ℕ) : (run a b n).1 ≤ a+b ∧ (run a b n).2 ≤ a+b := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,step]
    split
    · exact ih
    · exact ⟨ih.2,(Nat.mod_le _ _).trans ih.1⟩

def record (p : ℕ × ℕ) := push p.1.bits p.2.bits

theorem space (a b n : ℕ) :
    (record (run a b n)).length ≤ 3 * (a+b).bits.length + 1 := by
  obtain ⟨u,v⟩ := bound a b n
  have h := Binary.size_mono u
  have k := Binary.size_mono v
  rw [record,push_length]
  omega

end Euclid

open Euclid
variable {X : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {a b : X → ℕ}

theorem Binary.gcd (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => (a x).gcd (b x)) := by
  have h : Builds ε ok enc (fun x => record (run (a x) (b x) (2*(b x).bits.length))) := by
    apply Builds.scan (fun x n => record (run (a x) (b x) n))
      ((Unary.const enc 2).mul hb.size) (ha.field hb) ?_
      (((Unary.const enc 3).mul (ha.add hb).size).add (.const _ 1)).size
      (fun _ _ _ => space _ _ _)
    intro Y code u k _ _ _ hs
    let p := fun y => run (a (u y)) (b (u y)) (k y)
    have x : Binary ε ok code (fun y => (p y).1) := hs.fst
    have y : Binary ε ok code (fun y => (p y).2) := hs.snd
    apply ((y.eq (.const _ 0)).select hs (y.field (x.mod y))).congr
    intro t
    change (if (p t).2 = 0 then record (p t) else record ((p t).2,(p t).1 % (p t).2)) =
      record (step (p t))
    rw [step,apply_ite record]
  have q : Binary ε ok enc (fun x => (run (a x) (b x) (2*(b x).bits.length)).1) := h.fst
  exact q.cong (fun _ => result _ _)

end Holant.Oracle
