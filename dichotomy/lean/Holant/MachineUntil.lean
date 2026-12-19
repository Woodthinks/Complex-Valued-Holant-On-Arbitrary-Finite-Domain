import Holant.MachineTraverse
import Holant.MachineExcept

/-!
# Iteration with first-error termination

Only successful accumulator values need a storage bound. The first
exception is returned unchanged. Its size follows from the time bound
for a single iteration on a successful accumulator.
-/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding

variable {X : Type} {enc : X → Word} {n m : X → ℕ}
variable {A E : X → Type} {a : ∀ x, A x → Word} {e : ∀ x, E x → Word}

theorem scanExcept (f : ∀ x, ℕ → Except (E x) (A x))
    (hn : Counts enc n) (init : Tape enc (fun x => err (e x) (a x)) (fun x => f x 0))
    (halt : ∀ x k, k < n x → ∀ u, f x k = .error u → f x (k+1) = .error u)
    (step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ) (v : ∀ y, A (r y)),
      (∀ y, k y < n (r y)) → Computes code (fun y => enc (r y)) → Counts code k →
      Tape code (fun y => a (r y)) v → (∀ y, f (r y) (k y) = .ok (v y)) →
      Tape code (fun y => err (e (r y)) (a (r y))) (fun y => f (r y) (k y+1)))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x, ∀ k ≤ n x, ∀ v, f x k = .ok v → (a x v).length ≤ m x) :
    Tape enc (fun x => err (e x) (a x)) (fun x => f x (n x)) := by
  let Y := {p : (x : X) × Fin (n x) × A x // f p.1 p.2.1.val = .ok p.2.2}
  let r := fun y : Y => y.val.1
  let k := fun y : Y => y.val.2.1.val
  let v := fun y : Y => y.val.2.2
  let code := fun y => push (enc (r y)) (push (unary (k y)) (a (r y) (v y)))
  have hr : Computes code (fun y => enc (r y)) := .first _ _
  have ht : Computes code (fun y => push (unary (k y)) (a (r y) (v y))) := .second _ _
  have h := step r k v (fun y => y.val.2.1.isLt) hr ht.fst ht.snd (fun y => y.property)
  obtain ⟨b,hb⟩ := h.build.length
  let w := fun x => (enc x).length
  let c := PolyCost.const w
  have t := (((c 2).mul (PolyCost.identity w)).add (c 1)).add
    ((((c 2).mul hn.size).add (c 1)).add poly)
  have cost := init.build.length.add (t.trans (g := fun x =>
      b.eval (2*w x+1+(2*n x+1+m x))) ⟨b,fun _ => le_rfl⟩)
  refine scan f hn init ?_ cost ?_
  · intro Z input q j hj hq hi hs
    apply hs.splitExcept
    · intro U src t' u ht' _ he
      exact (hs.read t' ht').cong (fun y =>
        (he y).trans (halt _ _ (hj (t' y)) _ (he y)).symm)
    · intro U src t' u ht' hu he
      exact step (q ∘ t') (j ∘ t') u (fun y => hj (t' y)) (hq.read _ ht') (hi.read _ ht') hu he
  · intro x j hj
    induction j with
    | zero => exact Nat.le_add_right _ _
    | succ j ih =>
      have hj' : j < n x := hj
      cases he : f x j with
      | error u =>
        rw [halt _ _ hj' u he,← he]
        exact ih hj'.le
      | ok u =>
        let y : Y := ⟨⟨x,⟨j,hj'⟩,u⟩,he⟩
        apply le_trans _ (Nat.le_add_left _ _)
        apply (hb y).trans
        apply b.eval_mono
        simp only [code,y,r,k,v,push_length,unary,List.length_replicate,w]
        have t' := size x j hj'.le u he
        omega

end Holant.Oracle.Tape
