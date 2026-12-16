import Holant.MachineDivision

/-!
# Polynomial-time scans with access to the original input

The loop invariant is a single word. A step program receives the original
input, the current unary index, and this word. The bound on the invariant
is separate from the cost of the step program. This rule applies to the
arithmetic operations below, even when their numeric values are large.
-/

set_option autoImplicit false
namespace Holant.Oracle
open Holant.Encoding (unary push push_length)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n b : X → ℕ}

theorem Unary.read {Y : Type} {code : Y → Word} (h : Unary ε ok enc n)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Unary ε ok code (fun y => n (a y)) := ha.compose (h.pullback a)

theorem Builds.read {Y : Type} {code : Y → Word} {f : X → Word} (h : Builds ε ok enc f)
    (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y))) :
    Builds ε ok code (fun y => f (a y)) := ha.compose (h.pullback a)

theorem Builds.scan (s : X → ℕ → Word) (hn : Unary ε ok enc n)
    (start : Builds ε ok enc (fun x => s x 0))
    (step : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → ℕ),
      (∀ y, k y < n (a y)) → Builds ε ok code (fun y => enc (a y)) →
      Unary ε ok code k → Builds ε ok code (fun y => s (a y) (k y)) →
      Builds ε ok code (fun y => s (a y) (k y + 1)))
    (poly : PolyCost (fun x => (enc x).length) b)
    (size : ∀ x, ∀ t ≤ n x, (s x t).length ≤ b x) :
    Builds ε ok enc (fun x => s x (n x)) := by
  let clock := fun x => unary (n x)
  let record := fun x t => push (push (enc x) (unary t)) (s x t)
  have hs : Builds ε ok enc (fun x => record x 0) :=
    ((Builds.identity enc).field (.const _ (unary 0))).field start
  have hstep : Builds ε ok (fun y : Builds.Stage clock => record y.1 y.2.val)
      (fun y => record y.1 (y.2.val+1)) := by
    let a := fun y : Builds.Stage clock => y.1
    let k := fun y : Builds.Stage clock => y.2.val
    let code := fun y => record (a y) (k y)
    have hd : Builds ε ok code (fun y => push (enc (a y)) (unary (k y))) := .first _ _
    have hx : Builds ε ok code (fun y => enc (a y)) := hd.fst
    have hi : Unary ε ok code k := hd.snd
    have hm : Builds ε ok code (fun y => s (a y) (k y)) := .second _ _
    have kt (y) : k y < n (a y) := by simpa [a,k,clock,unary] using y.2.isLt
    exact (hx.field (hi.add (.const _ 1))).field (step a k kt hx hi hm)
  let len := fun x => (enc x).length
  have c := PolyCost.const len
  have p := ((((c 2).mul (PolyCost.identity len)).add (c 1)).add hn.size)
  obtain ⟨l,hl⟩ := (((c 2).mul p).add (c 1)).add poly
  have hsize : ∀ x, ∀ t ≤ (clock x).length, (record x t).length ≤ l.eval (enc x).length := by
    intro x t ht
    simp only [clock,unary,List.length_replicate] at ht
    have ht' := size x t ht
    refine le_trans ?_ (hl x)
    simp only [record,push_length,unary,List.length_replicate,len]
    omega
  have h := Builds.iterate record hn hs hstep ⟨l,hsize⟩
  have result : Builds ε ok enc (fun x => s x (clock x).length) := h.compose
    (Builds.second (fun x => push (enc x) (unary (clock x).length)) _)
  simpa only [clock,unary,List.length_replicate] using result

end Holant.Oracle
