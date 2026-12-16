import Holant.MachineProduct

/-! Long division. After reading each prefix, one conditional subtraction
suffices to update the remainder. The same scan handles zero divisors
with the conventions of natural division in Lean. -/

set_option autoImplicit false
namespace Holant.Oracle.Binary
open Holant.Encoding (push push_length)

def trial (a b i : ℕ) :=
  top a i % b + top a i % b + (incoming a i).toNat

def correction (b t : ℕ) (c : ℕ) := if 0 < b ∧ b ≤ t then c else 0

theorem divide_step (a b i : ℕ) (h : i < a.bits.length) :
    top a (i+1)/b = top a i / b + top a i / b + correction b (trial a b i) 1 ∧
    top a (i+1)%b = trial a b i - correction b (trial a b i) b := by
  by_cases hb : b = 0
  · simp [correction,trial,top_succ _ _ h,hb,Nat.two_mul,Nat.add_comm]
  have hp := Nat.pos_of_ne_zero hb
  have e : top a (i+1) = trial a b i + b * (top a i/b + top a i/b) := by
    calc
      _ = (incoming a i).toNat + 2 * (top a i % b + b * (top a i / b)) := by
        rw [Nat.mod_add_div,top_succ _ _ h]
      _ = _ := by unfold trial; ring
  have lt : trial a b i < b+b := by
    have hm := Nat.mod_lt (top a i) hp
    unfold trial
    cases incoming a i <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [e,Nat.add_mul_div_left _ _ hp,Nat.add_mul_mod_self_left]
  by_cases he : b ≤ trial a b i
  · have m : trial a b i = trial a b i - b + b*1 := by omega
    have d : trial a b i / b = 1 := by
      calc
        _ = (trial a b i - b + b*1)/b := congrArg (· / b) m
        _ = _ := by rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (by omega)]
    rw [d,Nat.mod_eq_sub_mul_div,d]
    simp [correction,he,hp,Nat.add_comm]
  · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge he),Nat.mod_eq_of_lt (Nat.lt_of_not_ge he)]
    simp [correction,he]

def pairCode (a b i : ℕ) := push (top a i / b).bits (top a i % b).bits

theorem pair_size (a b i : ℕ) : (pairCode a b i).length ≤ 3 * a.bits.length + 1 := by
  rw [pairCode,push_length]
  have h₁ : (top a i / b).bits.length ≤ a.bits.length :=
    size_mono ((Nat.div_le_self _ _).trans (top_le _ _))
  have h₂ : (top a i % b).bits.length ≤ a.bits.length :=
    size_mono ((Nat.mod_le _ _).trans (top_le _ _))
  omega

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {a b : X → ℕ}

theorem division (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Builds ε ok enc (fun x => push (a x / b x).bits (a x % b x).bits) := by
  have h0 : Builds ε ok enc (fun x => pairCode (a x) (b x) 0) := by
    simpa [pairCode] using Builds.const (ε := ε) (ok := ok) enc (push (Nat.bits 0) (Nat.bits 0))
  have e : Builds ε ok enc (fun x => pairCode (a x) (b x) (a x).bits.length) := by
    apply Builds.scan (fun x => pairCode (a x) (b x)) ha.size h0 ?_
      (((Unary.const enc 3).mul ha.size).add (.const _ 1)).size (fun _ _ _ => pair_size _ _ _)
    intro Y code f i hi hf hk hs
    have q : Binary ε ok code (fun y => top (a (f y)) (i y) / b (f y)) := hs.fst
    have r : Binary ε ok code (fun y => top (a (f y)) (i y) % b (f y)) := hs.snd
    have bv := hb.read f hf
    have c := ((ha.read f hf).incoming_bit hk).number Bool.toNat
    have t := (r.add r).add c.binary
    have cond := ((Binary.const _ 0).lt bv).and (bv.le t)
    have q' := (q.add q).add (cond.binary (.const _ 1) (.const _ 0))
    have r' := t.sub (cond.binary bv (.const _ 0))
    apply (q'.field r').congr
    intro y
    obtain ⟨he,hg⟩ := divide_step (a (f y)) (b (f y)) (i y) (hi y)
    unfold pairCode
    rw [he,hg]
    rfl
  simpa only [pairCode,top_all] using e

theorem div (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => a x / b x) := (ha.division hb).fst

theorem mod (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => a x % b x) := (ha.division hb).snd

end Holant.Oracle.Binary
