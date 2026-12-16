import Holant.MachinePacking

/-!
# Decoding two-field records

The head marker of a field is either false (end) or true followed by
one payload bit. Decoding consumes a private copy and separates the suffix
from the reversed payload. A projection transfers the desired component
and erases the other one.
-/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (push_length)

variable {ε : Bool} {A : Answer}

namespace Program

def recordTail (k : ℕ) (v : Option Bool) : Program ε :=
  (pop k).seq (push (k+1) (v.getD false))

def recordBody (k : ℕ) : Bool → Program ε
  | true => (pop k).seq (branch k (recordTail k))
  | false => (pop k).seq (move k (k+2) (k+3))

def separate (k : ℕ) : Program ε := loop k (recordBody k)

theorem separate_run {k : ℕ} {s : Store} (hs : s k = []) (hr : Fresh s (k+2))
    (x y : Word) :
    (separate (ε := ε) k).Run A (s.put k (Encoding.push x y))
      ((s.put (k+1) (x.reverse ++ s (k+1))).put (k+2) y)
      (5*x.length + (6*y.length+5)) := by
  induction x generalizing s with
  | nil =>
    have hp : (pop (ε := ε) k).Run A (s.put k (false::y)) (s.put k y) 1 := by
      simpa using (run_pop (ε := ε) (A := A) (s.put k (false::y)) k)
    have hm := move_run (ε := ε) (A := A) (i := k) (j := k+2) (k := k+3)
      (by omega) (by omega) (by omega) hs hr.succ.get y
    rw [hr.get,List.append_nil] at hm
    have tail : (separate (ε := ε) k).Run A (s.put (k+2) y) (s.put (k+2) y) 1 :=
      loop_done _ _ (by simp [hs])
    have p := loop_more (A := A) k (recordBody k) (b := false)
      (by simp) (hp.seq hm) tail
    rw [List.reverse_nil,List.nil_append,Store.same,List.length_nil,
        show 5*0+(6*y.length+5)=1+(1+(6*y.length+2)+1) by omega]
    exact p
  | cons b x ih =>
    let rest := Encoding.push x y
    let t := s.put (k+1) (b :: s (k+1))
    have hp : (pop (ε := ε) k).Run A (s.put k (true::b::rest)) (s.put k (b::rest)) 1 := by
      simpa using run_pop (ε := ε) (A := A) (s.put k (true::b::rest)) k
    have hq : (recordTail (ε := ε) k (some b)).Run A (s.put k (b::rest)) (t.put k rest) 2 := by
      have h := (run_pop (ε := ε) (A := A) (s.put k (b::rest)) k).seq (run_push _ (k+1) b)
      unfold t recordTail
      rw [Store.commute (i := k+1) (j := k) (by omega)]
      simpa using h
    have hb := hp.seq (run_branch k (recordTail k) (b := some b) (by simp) hq)
    have htail := ih (s := t) (by simp [t,hs]) (hr.put (by omega) _)
    have he : t.put (k+1) (x.reverse ++ t (k+1)) =
        s.put (k+1) ((b::x).reverse ++ s (k+1)) := by
      simp [t,List.append_assoc]
    rw [he] at htail
    rw [List.length_cons,show 5 * (x.length + 1) + (6*y.length+5) =
      1 + (1+(1+2)+(5*x.length+(6*y.length+5))) by omega]
    exact loop_more k (recordBody k) (b := true) (by simp [Encoding.push]) hb htail

theorem copy_separate {i k : ℕ} (hi : i < k) {s : Store} (hs : Fresh s k)
    {x y : Word} (h : s i = Encoding.push x y) :
    ((copy (ε := ε) i k (k+1)).seq (separate k)).Run A s
      ((s.put (k+1) x.reverse).put (k+2) y)
      (7*(s i).length+2+(5*x.length+(6*y.length+5))) := by
  have cp := copy_run (ε := ε) (A := A) (i := i) (j := k) (k := k+1)
    (by omega) (by omega) (by omega) hs.succ.get
  rw [hs.get,List.append_nil] at cp
  have sp := separate_run (ε := ε) (A := A) hs.get hs.succ.succ x y
  rw [← h,hs.succ.get,List.append_nil] at sp
  exact cp.seq sp

def projection (left : Bool) (i j k : ℕ) : Program ε :=
  ((copy i k (k+1)).seq (separate k)).seq
    (if left then (erase (k+2)).seq (revTo (k+1) j)
     else (erase (k+1)).seq (move (k+2) j (k+3)))

theorem projection_exec (left : Bool) {i j k : ℕ} (hi : i < k) (hj : j < k)
    {s : Store} (hs : Fresh s k) {x y : Word} (h : s i = Encoding.push x y) :
    (projection (ε := ε) left i j k).Exec A s
      (s.put j ((if left then x else y) ++ s j)) (30*((Encoding.push x y).length+1)) := by
  have p := copy_separate (ε := ε) (A := A) hi hs h
  rw [h] at p
  cases left with
  | true =>
    have he := erase_run (ε := ε) (A := A) (k+2)
      ((s.put (k+1) x.reverse).put (k+2) y)
    rw [Store.here,Store.put_put,(hs.succ.reserve x.reverse).restore] at he
    have rev := revTo_aux (ε := ε) (A := A) (show k+1 ≠ j by omega) x.reverse s
    rw [hs.succ.restore,List.reverse_reverse,List.length_reverse] at rev
    refine (p.seq (he.seq rev)).exec.mono ?_
    rw [push_length]
    omega
  | false =>
    have he := erase_run (ε := ε) (A := A) (k+1)
      ((s.put (k+1) x.reverse).put (k+2) y)
    rw [Store.away (show k+1 ≠ k+2 by omega),Store.here,List.length_reverse,
      Store.commute (i := k+2) (j := k+1) (by omega),Store.put_put,hs.succ.restore] at he
    have mv := move_run (ε := ε) (A := A) (i := k+2) (j := j) (k := k+3)
      (by omega) (by omega) (by omega) hs.succ.succ.get hs.succ.succ.succ.get y
    refine (p.seq (he.seq mv)).exec.mono ?_
    rw [push_length]
    omega

end Program

namespace Builds

variable {X : Type} {enc : X → Word} {ok : Answer → Prop}

theorem project (left : Bool) (f g : X → Word) :
    Builds ε ok (fun x => Encoding.push (f x) (g x)) (fun x => if left then f x else g x) := by
  intro i j k _ hi hj
  refine ⟨.projection left i j k,⟨30,1⟩,fun x => ⟨?_,?_⟩⟩
  · simp only [Bound.eval,pow_one,push_length]
    split <;> omega
  · intro A _ s hs hfr
    simp only [Bound.eval,pow_one]
    exact Program.projection_exec left hi hj hfr hs

theorem first (f g : X → Word) :
    Builds ε ok (fun x => Encoding.push (f x) (g x)) f := project true f g

theorem second (f g : X → Word) :
    Builds ε ok (fun x => Encoding.push (f x) (g x)) g := project false f g

theorem fst {f g : X → Word} (h : Builds ε ok enc (fun x => Encoding.push (f x) (g x))) :
    Builds ε ok enc f := h.compose (first f g)

theorem snd {f g : X → Word} (h : Builds ε ok enc (fun x => Encoding.push (f x) (g x))) :
    Builds ε ok enc g := h.compose (second f g)

end Builds
end Holant.Oracle

