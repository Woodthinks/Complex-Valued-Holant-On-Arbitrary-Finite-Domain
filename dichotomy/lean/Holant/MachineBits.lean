import Holant.MachineDivision

/-!
# Binary windows of an oracle answer

A left shift of the read head is a list drop. A bounded window may end
in zeros. The program emits each requested bit only when its suffix is
nonzero, giving the canonical little-endian encoding even for zero.
-/

set_option autoImplicit false
namespace Holant.Oracle

def value : Word → ℕ
  | [] => 0
  | b :: w => Nat.bit b (value w)

theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => rw [Nat.bits_append_bit n b h,value,ih]

theorem value_drop (w : Word) (n : ℕ) : value (w.drop n) = value w / 2^n := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    cases w with
    | nil => simp [value]
    | cons b w =>
      rw [List.drop_succ_cons,ih,value,pow_succ',← Nat.div_div_eq_div_mul,Nat.bit_div_two]

theorem value_take (w : Word) (n : ℕ) : value (w.take n) = value w % 2^n := by
  induction n generalizing w with
  | zero => rw [List.take_zero,value,pow_zero,Nat.mod_one]
  | succ n ih =>
    cases w with
    | nil => simp [value]
    | cons b w =>
      rw [List.take_succ_cons, value,ih,value]
      have h : Nat.bit b (value w) = Nat.bit b (value w % 2^n) + 2^(n+1) * (value w / 2^n) := by
        calc
          _ = Nat.bit b (value w % 2^n + 2^n * (value w / 2^n)) :=
            congrArg (Nat.bit b) (Nat.mod_add_div _ _).symm
          _ = _ := by rw [Nat.bit_add',Nat.bit_false_apply,pow_succ',Nat.mul_assoc]
      rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
        (Nat.bit_lt_two_pow_succ_iff.mpr (Nat.mod_lt _ (by positivity)))]

def flag (b : Bool) : Word := if b then [true] else []

theorem zeros (w : Word) : (w.flatMap flag).head? = none ↔ value w = 0 := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    cases b <;> simp [flag,value] at ih ⊢
    exact ih

def leading (w : Word) : Word := if value w = 0 then [] else w.take 1

theorem normalized (w : Word) :
    (List.ofFn (fun i : Fin w.length => leading (w.drop i.val))).flatten = (value w).bits := by
  induction w with
  | nil => simp [value]
  | cons b w ih =>
    simp only [List.length_cons,List.ofFn_succ,List.flatten_cons,Fin.val_zero,List.drop_zero,
      Fin.val_succ,List.drop_succ_cons,ih]
    unfold leading
    rw [value]
    by_cases e : Nat.bit b (value w) = 0
    · rw [ite_eq_left e,e,(Nat.bit_eq_zero_iff.mp e).1]
      simp
    · rw [ite_eq_right e,Nat.bits_append_bit _ _ (Nat.bit_ne_zero_iff.mp e)]
      simp

namespace Builds
variable {ε : Bool} {ok : Answer → Prop} {X : Type} {enc f : X → Word}
variable {n k d : X → ℕ}

theorem canonical (hf : Builds ε ok enc f) :
    Builds ε ok enc (fun x => (value (f x)).bits) := by
  apply (collect (fun x i => leading ((f x).drop i.val)) (Unary.length hf) ?_).congr
  · exact fun _ => normalized _
  let len := fun x => (f x).length
  have suffix := (hf.atBase len).drop (Unary.index enc len)
  have isZero := ((suffix.map flag).head.map (fun b => b = none)).iff
    (fun _ => zeros _)
  exact isZero.select (.const _ []) (suffix.take (.const _ 1))

theorem bits_window (hn : Builds ε ok enc (fun x => (n x).bits))
    (hk : Unary ε ok enc k) (hd : Unary ε ok enc d) :
    Builds ε ok enc (fun x => (n x / 2^(k x) % 2^(d x)).bits) := by
  apply ((hn.drop hk).take hd).canonical.congr
  intro x
  rw [value_take,value_drop,value_bits]

end Builds
end Holant.Oracle
