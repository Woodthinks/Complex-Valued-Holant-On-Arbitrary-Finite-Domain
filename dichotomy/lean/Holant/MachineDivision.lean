import Holant.MachineDecision
import Mathlib.Algebra.BigOperators.Fin

/-! Unary tabulation, bounded quotient and remainder, and fixed finite lookups. -/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (unary)

variable {ε : Bool} {ok : Answer → Prop} {X Y : Type} {enc : X → Word}

theorem Known.conditional {p : X → Prop} [∀ x, Decidable (p x)] {f g : X → Y}
    (hp : Known ε ok enc p) (hf : Known ε ok enc f) (hg : Known ε ok enc g) :
    Known ε ok enc (fun x => if p x then f x else g x) := by
  classical
  apply (hp.map₂ (hf.map₂ hg Prod.mk)
    (fun b pair => if b then pair.1 else pair.2)).cong
  intro x
  dsimp only
  split <;> simp_all

theorem Known.finite [Fintype Y] [Nonempty Y] {f : X → Y}
    (h : ∀ i : Y, Known ε ok enc (fun x => f x = i)) :
    Known ε ok enc f := by
  classical
  let d := Classical.choice (inferInstance : Nonempty Y)
  have aux (s : Finset Y) : Known ε ok enc
      (fun x => if f x ∈ s then f x else d) := by
    induction s using Finset.induction_on with
    | empty => simpa using Known.const (ε := ε) (ok := ok) enc d
    | @insert i s _ ih =>
      apply ((h i).conditional (.const _ i) ih).cong
      intro x
      by_cases he : f x = i <;> simp [he]
  simpa using aux Finset.univ

namespace Unary
variable {n m : X → ℕ}

theorem asFin {b : ℕ} [NeZero b] {f : X → Fin b}
    (h : Unary ε ok enc (fun x => (f x).val)) :
    Known ε ok enc f := by
  apply Known.finite
  intro i
  apply (h.eq (.const _ i.val)).iff
  exact fun x => Fin.ext_iff.symm

private theorem tabs (j : ℕ) (f : Fin j → ℕ) :
    (List.ofFn (fun i => unary (f i))).flatten = unary (∑ i, f i) := by
  induction j with
  | zero => simp [unary]
  | succ j ih =>
    rw [List.ofFn_succ,List.flatten_cons,ih (fun i => f i.succ),Fin.sum_univ_succ]
    simp only [unary,List.replicate_add]

theorem sum (f : (x : X) → Fin (n x) → ℕ)
    (hn : Unary ε ok enc n)
    (hf : Unary ε ok (atIndex enc n) (fun a => f a.1 a.2)) :
    Unary ε ok enc (fun x => ∑ i, f x i) :=
  (Builds.collect (fun x i => unary (f x i)) hn hf).congr (fun _ => tabs _ _)

private theorem count_lt {b a : ℕ} (h : b ≤ a) :
    (∑ i : Fin a, if i.val < b then 1 else 0) = b := by
  induction a generalizing b with
  | zero => simp [show b = 0 by omega]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.zero_lt_succ,ite_true,Fin.val_succ,Nat.succ_lt_succ_iff]
      rw [ih (show b ≤ a by omega),Nat.add_comm]

theorem div (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Unary ε ok enc (fun x => n x / m x) := by
  let summand := fun (x : X) (i : Fin (n x)) =>
    if 0 < m x ∧ (i.val + 1) * m x ≤ n x then 1 else 0
  have j := index (ε := ε) (ok := ok) enc n
  have b := hm.atBase n
  have h := ((const _ 0).lt b).and (((j.add (.const _ 1)).mul b).le (hn.atBase n))
  apply (sum summand hn (h.choose (.const _ 1) (.const _ 0))).cong
  intro x
  rw [← count_lt (Nat.div_le_self (n x) (m x))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [summand]
  by_cases e : 0 < m x
  · simp only [e,true_and,← Nat.le_div_iff_mul_le e,Nat.lt_iff_add_one_le]
  · simp [show m x = 0 by omega]

theorem mod (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Unary ε ok enc (fun x => n x % m x) := by
  apply (hn.sub (hm.mul (hn.div hm))).cong
  intro x
  exact Nat.mod_eq_sub_mul_div.symm

end Unary
end Holant.Oracle
