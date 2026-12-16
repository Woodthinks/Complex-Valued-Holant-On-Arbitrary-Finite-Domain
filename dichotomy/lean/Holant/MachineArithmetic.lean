import Holant.MachineCollect

/-! Arithmetic on unary words and the two inputs of a tabulation step. -/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (unary)

variable {ε : Bool} {ok : Answer → Prop} {X : Type} {enc : X → Word}
variable {f g n : X → ℕ}

theorem Builds.base (enc : X → Word) (n : X → ℕ) :
    Builds ε ok (atIndex enc n) (fun a => enc a.1) :=
  Builds.first (fun a : Range n => enc a.1) (fun a => unary a.2.val)

theorem Builds.atBase {w : X → Word} (h : Builds ε ok enc w) (n : X → ℕ) :
    Builds ε ok (atIndex enc n) (fun a => w a.1) :=
  (Builds.base enc n).compose (h.pullback Sigma.fst)

namespace Unary

theorem const (enc : X → Word) (c : ℕ) : Unary ε ok enc (fun _ => c) :=
  Builds.const enc (unary c)

theorem index (enc : X → Word) (n : X → ℕ) :
    Unary ε ok (atIndex enc n) (fun a => a.2.val) :=
  Builds.second (fun a : Range n => enc a.1) (fun a => unary a.2.val)

theorem atBase (h : Unary ε ok enc f) (n : X → ℕ) :
    Unary ε ok (atIndex enc n) (fun a => f a.1) := Builds.atBase h n

theorem cong (h : Unary ε ok enc f) (e : ∀ a, f a = g a) : Unary ε ok enc g :=
  h.congr (fun x => congrArg unary (e x))

theorem size (h : Unary ε ok enc f) : PolyCost (fun x => (enc x).length) f := by
  simpa [unary] using h.length

theorem length {w : X → Word} (h : Builds ε ok enc w) :
    Unary ε ok enc (fun x => (w x).length) := by
  apply (h.map (fun _ => [true])).congr
  intro x
  dsimp only [unary]
  induction w x with
  | nil => rfl
  | cons b l ih => simp [List.replicate_succ,ih]

theorem add (hf : Unary ε ok enc f) (hg : Unary ε ok enc g) :
    Unary ε ok enc (fun x => f x + g x) :=
  (hf.append hg).congr (fun _ => by simp only [unary,List.replicate_add])

theorem mul (hf : Unary ε ok enc f) (hg : Unary ε ok enc g) :
    Unary ε ok enc (fun x => f x * g x) := by
  have e (a b : ℕ) : copies (unary b) a = unary (a*b) := by
    induction a with
    | zero => simp [copies,unary]
    | succ a ih =>
      rw [copies,ih,Nat.succ_mul,Nat.add_comm]
      simp only [unary,List.replicate_add]
  apply (hf.repeatWith hg).congr
  intro x
  rw [show (unary (f x)).length = f x by simp [unary]]
  exact e _ _

theorem pow (hf : Unary ε ok enc f) (a : ℕ) :
    Unary ε ok enc (fun x => f x ^ a) := by
  induction a with
  | zero => simpa using const (ε := ε) (ok := ok) enc 1
  | succ a ih => simpa only [pow_succ] using ih.mul hf

theorem bound (enc : X → Word) (p : Bound) :
    Unary ε ok enc (fun x => p.eval (enc x).length) :=
  Builds.unary_clock enc p true

end Unary
end Holant.Oracle

