import Holant.MachineSubtract

/-!
# Binary multiplication and unary powers

The scan inserts bits from most to least significant. Multiplication
doubles the current product and adds the right factor when the next
digit is set. All intermediate products fit the sum of the input widths.
-/

set_option autoImplicit false
namespace Holant.Oracle
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {a b k : X → ℕ}

namespace Binary

def top (a t : ℕ) := a / 2^(a.bits.length-t)
def incoming (a t : ℕ) := digit a (a.bits.length-(t+1))

@[simp] theorem top_zero (a : ℕ) : top a 0 = 0 := div_past_end _ _ le_rfl
@[simp] theorem top_all (a : ℕ) : top a a.bits.length = a := by simp [top]
theorem top_le (a t : ℕ) : top a t ≤ a := Nat.div_le_self _ _

theorem top_succ (a t : ℕ) (h : t < a.bits.length) :
    top a (t+1) = (incoming a t).toNat + 2 * top a t := by
  unfold top incoming
  rw [digit_split a (a.bits.length-(t+1)),show a.bits.length-(t+1)+1 = a.bits.length-t by omega]

theorem incoming_bit (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Known ε ok enc (fun x => incoming (a x) (k x)) :=
  ha.bitAt (ha.size.sub (hk.add (.const _ 1)))

theorem scan (s : X → ℕ → ℕ) (hk : Unary ε ok enc k)
    (hs : Binary ε ok enc (fun x => s x 0))
    (step : ∀ {Y : Type} {code : Y → Word} (f : Y → X) (i : Y → ℕ),
      (∀ y, i y < k (f y)) → Builds ε ok code (fun y => enc (f y)) →
      Unary ε ok code i → Binary ε ok code (fun y => s (f y) (i y)) →
      Binary ε ok code (fun y => s (f y) (i y+1)))
    (poly : PolyCost (fun x => (enc x).length) b)
    (size : ∀ x, ∀ i ≤ k x, (s x i).bits.length ≤ b x) :
    Binary ε ok enc (fun x => s x (k x)) :=
  Builds.scan (fun x i => (s x i).bits) hk hs step poly size

theorem size_mono {m n : ℕ} (h : m ≤ n) : m.bits.length ≤ n.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_eq_bits_len]
  exact Nat.size_le_size h

theorem size_mul (a b : ℕ) : (a*b).bits.length ≤ a.bits.length + b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact (Nat.mul_le_mul_right _ (bound a _ le_rfl).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (bound b _ le_rfl) (by positivity))

theorem size_pow (a n : ℕ) : (a^n).bits.length ≤ 1+n*a.bits.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,← Nat.add_assoc]
    exact (size_mul _ _).trans (Nat.add_le_add_right ih _)

theorem mul (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => a x * b x) := by
  let state := fun x i => top (a x) i * b x
  have h0 : Binary ε ok enc (fun x => state x 0) := by
    simpa [state] using Binary.const (ε := ε) (ok := ok) enc 0
  have result : Binary ε ok enc (fun x => state x (a x).bits.length) := by
    apply scan state ha.size h0 ?_ (ha.size.add hb.size).size ?_
    · intro Y code f i hi hf hk hs
      have next := (ha.read f hf).incoming_bit hk
      have extra := (next.map (fun bit => bit = true)).binary (hb.read f hf) (.const _ 0)
      apply ((hs.add hs).add extra).cong
      intro y
      unfold state
      rw [top_succ _ _ (hi y)]
      cases incoming (a (f y)) (i y) <;> simp [Nat.add_mul,Nat.two_mul,Nat.add_comm]
    · intro x i _
      exact (size_mono (Nat.mul_le_mul_right _ (top_le (a x) i))).trans (size_mul _ _)
  simpa only [state,top_all] using result

theorem pow (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Binary ε ok enc (fun x => a x ^ k x) := by
  have h0 : Binary ε ok enc (fun x => a x ^ 0) := by
    simpa using Binary.const (ε := ε) (ok := ok) enc 1
  apply scan (fun x i => a x ^ i) hk h0 ?_
    ((Unary.const enc 1).add (hk.mul ha.size)).size ?_
  · intro Y code f i _ hf _ hs
    apply (hs.mul (ha.read f hf)).cong
    intro y
    rw [pow_succ]
  · intro x i hi
    exact (size_pow _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)

end Binary
end Holant.Oracle
