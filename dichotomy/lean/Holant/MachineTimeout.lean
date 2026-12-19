import Holant.CookStep
import Holant.MachineElement

/-!
# Automatic timeouts on unrecognized exceptional inputs

A deterministic polynomial-time machine on a promise is run up to its
declared time bound. Every register word remains of polynomial length
even on an input outside the promise. The resulting simulator is total.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Timeout
open Encoding Cook

variable (M : Machine false)

def value (s : M.State) : Word :=
  match M.code s.1 with
  | .halt i => s.2 i
  | _ => []

theorem halt {s : M.State} {w : Word} (h : M.step blank s = .inl w) :
    tick M s = s ∧ value M s = w := by
  cases hc : M.code s.1 <;> simp only [Machine.step,hc,Sum.inl.injEq,reduceCtorEq] at h
  case halt => simp only [tick,value,hc,h,and_self]

theorem pad {s : M.State} {w : Word} {t n : ℕ}
    (run : M.Runs blank s w t) (ht : t ≤ n) : value M ((tick M)^[n] s) = w := by
  induction run generalizing n with
  | halt h =>
    rw [Function.iterate_fixed (halt M h).1]
    exact (halt M h).2
  | @next s u y c t h _ ih =>
    obtain ⟨rfl,hc⟩ := tick_step M h
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply,hc]
      exact ih (by omega)

def record (s : M.State) : Word := push (unary s.1.val) (vector s.2)

def orbit (x : Word) (n : ℕ) := (tick M)^[n] (M.initial x [])

theorem storage (x : Word) (n : ℕ) (i : M.Index) :
    ((orbit M x n).2 i).length ≤ x.length + n := by
  induction n generalizing i with
  | zero =>
    simp only [orbit,Function.iterate_zero_apply,Machine.initial,Nat.add_zero]
    split
    · exact le_rfl
    · split <;> simp
  | succ n ih =>
    rw [show orbit M x (n+1) = tick M (orbit M x n) from Function.iterate_succ_apply' _ _ _]
    cases h : M.step blank (orbit M x n) with
    | inl w =>
      rw [(halt M h).1]
      exact (ih i).trans (Nat.le_succ _)
    | inr st =>
      obtain ⟨c,s⟩ := st
      obtain ⟨rfl,e⟩ := tick_step M h
      rw [e]
      exact Machine.step_size h ih i

theorem record_size (x : Word) {n k : ℕ} (hk : k ≤ n) :
    (record M (orbit M x k)).length ≤
      (2*M.states+1)+(M.extra+3)*(2*(x.length+n)+1) := by
  rw [record,push_length,unary,List.length_replicate]
  apply Nat.add_le_add
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (orbit M x k).1.isLt)) 1
  · exact vector_size _ (fun i => (storage M x k i).trans (Nat.add_le_add_left hk _))

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {s : X → M.State}

theorem control (h : Builds ε ok enc (fun x => record M (s x))) :
    Known ε ok enc (fun x => (s x).1) :=
  Unary.asFin (f := fun x => (s x).1) h.fst

theorem stack (h : Builds ε ok enc (fun x => record M (s x))) (i : M.Index) :
    Builds ε ok enc (fun x => (s x).2 i) := Builds.component (fun x => (s x).2) h.snd i

theorem finish (h : Builds ε ok enc (fun x => record M (s x))) :
    Builds ε ok enc (fun x => value M (s x)) := by
  apply (control M h).casesOn
  intro q
  let v := fun x : {x // (s x).1 = q} => x.val
  have eq (x : {x // (s x).1 = q}) : (s x.val).1 = q := x.property
  simp only [value,eq]
  cases M.code q with
  | halt i => exact (stack M h i).pullback v
  | _ => exact Builds.const _ _

theorem next (h : Builds ε ok enc (fun x => record M (s x))) :
    Builds ε ok enc (fun x => record M (tick M (s x))) := by
  apply (control M h).casesOn
  intro q
  let v := fun x : {x // (s x).1 = q} => x.val
  have eq (x : {x // (s x).1 = q}) : (s x.val).1 = q := x.property
  have g := fun i => (stack M h i).pullback v
  simp only [tick,eq]
  cases M.code q with
  | halt => exact h.pullback v
  | test i e a b =>
    exact ((g i).head.number (fun t => (select M t e a b).val)).field
      (Builds.vectorize _ g)
  | push i b l =>
    apply (Builds.const _ (unary l.val)).field
    apply Builds.vectorize
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Machine.update] using (Builds.const _ [b]).append (g i)
    · simpa [Machine.update,hj] using g j
  | pop i l =>
    apply (Builds.const _ (unary l.val)).field
    apply Builds.vectorize
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Machine.update] using (g i).drop (.const _ 1)
    · simpa [Machine.update,hj] using g j
  | query h => cases h

theorem simulate (p : Bound) : Builds ε ok (id : Word → Word)
    (fun x => value M (orbit M x (p.eval x.length))) := by
  have len := Unary.length (Builds.identity (ε := ε) (ok := ok) (id : Word → Word))
  have fuel : Unary ε ok id (fun x : Word => p.eval x.length) :=
    (Unary.const _ p.coeff).mul ((len.add (.const _ 1)).pow p.degree)
  apply finish M
  have b := len.size.add fuel.size
  have c := PolyCost.const (fun x : Word => x.length)
  refine Builds.scan (fun x n => record M (orbit M x n)) fuel ?_ ?_
    ((c (2*M.states+1)).add ((c (M.extra+3)).mul (((c 2).mul b).add (c 1)))) (fun x _ h => record_size M x h)
  · change Builds ε ok id (fun x : Word => push (unary M.start.val)
      (vector (M.initial x []).2))
    apply (Builds.const _ _).field
    apply Builds.vectorize
    intro i
    by_cases hi : i.val = 1
    · simpa [Machine.initial,hi] using! (Builds.identity (ε := ε) (ok := ok) (id : Word → Word))
    · simpa [Machine.initial,hi] using
        (Builds.const (ε := ε) (ok := ok) (id : Word → Word) [])
  · intro Y code a k _ _ _ hs
    exact (next M hs).congr (fun _ => congrArg (record M) (Function.iterate_succ_apply' _ _ _).symm)

end Holant.Oracle.Timeout

namespace Holant.Oracle
variable {X : Type} {enc f : X → Word}

theorem InFP.total (h : InFP enc f) {ε : Bool} {ok : Answer → Prop} :
    ∃ g : Word → Word, Builds ε ok id g ∧ ∀ x, g (enc x) = f x := by
  obtain ⟨M,p,h⟩ := h
  refine ⟨_,Timeout.simulate M p,?_⟩
  intro x
  obtain ⟨_,ht,hr⟩ := h x
  exact Timeout.pad M hr ht

theorem InFP.builds (h : InFP enc f) {ε : Bool} {ok : Answer → Prop} :
    Builds ε ok enc f := by
  obtain ⟨_,g,hg⟩ := h.total (ε := ε) (ok := ok)
  exact (g.pullback enc).congr hg

end Holant.Oracle
