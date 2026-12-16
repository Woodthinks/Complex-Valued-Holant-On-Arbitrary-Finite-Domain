import Holant.MachineSum

/-!
# Signed binary integers

A signed computation produces both the positive and negative parts. This
avoids branch conditions in arbitrary sums. Conversion is provided for
the sign-and-offset convention of the Holant answer word.
-/

set_option autoImplicit false
namespace Holant.Oracle
open Holant.Encoding (integer push)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n : X → ℕ}

/-- Binary positive part and binary negative part, at most one nonzero. -/
def Signed (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (z : X → ℤ) : Prop :=
  Binary ε ok enc (fun x => (z x).toNat) ∧ Binary ε ok enc (fun x => (-(z x)).toNat)

namespace Signed
variable {u v : X → ℤ}

theorem cong (h : Signed ε ok enc u) (e : ∀ x, u x = v x) : Signed ε ok enc v :=
  funext e ▸ h

theorem const (enc : X → Word) (z : ℤ) : Signed ε ok enc (fun _ => z) :=
  ⟨.const _ _,.const _ _⟩

theorem read {Y : Type} {code : Y → Word} (h : Signed ε ok enc u)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Signed ε ok code (fun y => u (a y)) :=
  ⟨h.1.read a ha,h.2.read a ha⟩

theorem balance {a b : X → ℕ} (ha : Binary ε ok enc a) (hb : Binary ε ok enc b)
    (h : ∀ x, u x = (a x : ℤ) - b x) : Signed ε ok enc u :=
  ⟨(ha.sub hb).cong (fun x => by have := h x; omega),
    (hb.sub ha).cong (fun x => by have := h x; omega)⟩

theorem absol (hu : Signed ε ok enc u) :
    Binary ε ok enc (fun x => (u x).natAbs) :=
  (hu.1.add hu.2).cong (fun x => by omega)

theorem neg (hu : Signed ε ok enc u) : Signed ε ok enc (fun x => -u x) :=
  ⟨hu.2,hu.1.cong (fun x => by simp)⟩

theorem add (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Signed ε ok enc (fun x => u x + v x) :=
  balance (hu.1.add hv.1) (hu.2.add hv.2) (fun _ => by omega)

theorem sub (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Signed ε ok enc (fun x => u x - v x) :=
  (hu.add hv.neg).cong (fun _ => (sub_eq_add_neg _ _).symm)

theorem mul (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Signed ε ok enc (fun x => u x * v x) := by
  apply balance ((hu.1.mul hv.1).add (hu.2.mul hv.2)) ((hu.1.mul hv.2).add (hu.2.mul hv.1))
  intro x
  have pu : u x = (↑(u x).toNat : ℤ) - ↑(-u x).toNat := by omega
  have pv : v x = (↑(v x).toNat : ℤ) - ↑(-v x).toNat := by omega
  conv_lhs => rw [pu,pv]
  push_cast
  ring

theorem zero (hu : Signed ε ok enc u) : Known ε ok enc (fun x => u x = 0) :=
  (hu.absol.eq (.const _ 0)).iff (fun _ => Int.natAbs_eq_zero)

theorem le (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Known ε ok enc (fun x => u x ≤ v x) :=
  ((hu.sub hv).1.eq (.const _ 0)).iff (fun _ => by dsimp only; omega)

theorem lt (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Known ε ok enc (fun x => u x < v x) :=
  (hv.le hu).not.iff (fun _ => not_le)

theorem eq (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Known ε ok enc (fun x => u x = v x) :=
  (hu.sub hv).zero.iff (fun _ => sub_eq_zero)

theorem quotient (hu : Signed ε ok enc u) (hv : Signed ε ok enc v)
    (h : ∀ x, u x = (n x : ℤ) * v x) (h0 : ∀ x, v x ≠ 0) :
    Binary ε ok enc n := by
  apply (hu.absol.div hv.absol).cong
  intro x
  rw [h,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_div_cancel _ (Int.natAbs_pos.mpr (h0 x))]

theorem sum (f : (x : X) → Fin (n x) → ℤ) (hn : Unary ε ok enc n)
    (hf : Signed ε ok (atIndex enc n) (fun y => f y.1 y.2)) :
    Signed ε ok enc (fun x => ∑ i, f x i) := by
  apply balance (Binary.sum (fun x i => (f x i).toNat) hn hf.1)
    (Binary.sum (fun x i => (-f x i).toNat) hn hf.2)
  intro x
  rw [Nat.cast_sum,Nat.cast_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by omega

theorem sum_fixed {I : Type} [Fintype I] {f : X → I → ℤ}
    (h : ∀ i, Signed ε ok enc (fun x => f x i)) :
    Signed ε ok enc (fun x => ∑ i, f x i) := by
  classical
  suffices e : ∀ s : Finset I, Signed ε ok enc (fun x => ∑ i ∈ s, f x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const (ε := ε) (ok := ok) enc 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

def code (z : ℤ) := push z.toNat.bits (-z).toNat.bits

theorem build (h : Signed ε ok enc u) : Builds ε ok enc (fun x => code (u x)) :=
  h.1.field h.2

theorem obtain_code (h : Builds ε ok enc (fun x => code (u x))) : Signed ε ok enc u :=
  ⟨h.fst,h.snd⟩

def offset : ℤ → ℕ
  | .ofNat n | .negSucc n => n

theorem integer_read (h : Builds ε ok enc (fun x => integer (u x))) :
    Signed ε ok enc u := by
  have off : Binary ε ok enc (fun x => offset (u x)) := by
    apply (h.drop (.const _ 1)).congr
    intro x
    dsimp only
    cases u x <;> rfl
  have sign := h.head.map (fun b => b = some true)
  apply balance (sign.binary (.const _ 0) off)
    (sign.binary (off.add (.const _ 1)) (.const _ 0))
  intro x
  cases u x <;> simp [integer,offset]
  omega

theorem integer_write (h : Signed ε ok enc u) :
    Builds ε ok enc (fun x => integer (u x)) := by
  have sign := h.lt (.const _ 0)
  apply (sign.select ((Builds.const _ [true]).append (h.2.sub (.const _ 1)))
    ((Builds.const _ [false]).append h.1)).congr
  intro x
  dsimp only
  cases u x <;> simp [integer]

end Signed

theorem Binary.signed (h : Binary ε ok enc n) :
    Signed ε ok enc (fun x => (n x : ℤ)) :=
  Signed.balance h (Binary.const _ 0) (fun _ => by simp)

theorem Known.signed {p : X → Prop} [∀ x, Decidable (p x)] {u v : X → ℤ}
    (h : Known ε ok enc p) (hu : Signed ε ok enc u) (hv : Signed ε ok enc v) :
    Signed ε ok enc (fun x => if p x then u x else v x) :=
  ⟨(h.binary hu.1 hv.1).cong (fun x => by dsimp only; split <;> rfl),
    (h.binary hu.2 hv.2).cong (fun x => by dsimp only; split <;> rfl)⟩

end Holant.Oracle
