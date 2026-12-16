import Holant.MachineArithmetic

/-! Dropping, retaining and reversing a data-dependent number of bits.
Popping past the end leaves the stack empty, exactly as for List.drop.
-/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (unary)

variable {ε : Bool} {A : Answer} {ok : Answer → Prop}

namespace Program

def cut (k : ℕ) : Program ε := loop k (fun _ => (pop k).seq (pop (k+1)))

theorem cut_exec {k : ℕ} {s : Store} (hfr : Fresh s k) (w x : Word) :
    (cut (ε := ε) k).Exec A (pair s k w x) (s.put (k+1) (x.drop w.length))
      (w.length*(2+1)+1) := by
  let states := fun t : ℕ => pair s k (w.drop t) (x.drop t)
  have h : (cut (ε := ε) k).Exec A (states 0) (states w.length)
      (w.length*(2+1)+1) := by
    refine drive k _ states w.length 2 (by simp [states]) ?_
    intro t ht
    have h₁ : states t k = w[t] :: w.drop (t+1) := by
      simp only [states,pair_clock,List.drop_eq_getElem_cons ht]
    refine ⟨w[t],by rw [h₁]; rfl,?_⟩
    have r := (run_pop (ε := ε) (A := A) (states t) k).seq (run_pop _ (k+1))
    rw [h₁,List.tail_cons,Store.away (show k+1 ≠ k by omega)] at r
    unfold states at r
    rw [pair_current] at r
    have e : (x.drop t).tail = x.drop (t+1) := by
      rw [← List.drop_one,List.drop_drop]
    unfold pair at r
    rw [e,Store.commute (i := k+1) (j := k) (by omega),Store.put_put,Store.put_put] at r
    exact r.exec
  simpa only [states,pair,List.drop_zero,List.drop_length,hfr.restore] using h

end Program

variable {X : Type} {enc f g : X → Word} {n m : X → ℕ}

namespace Builds

theorem reverse (hf : Builds ε ok enc f) :
    Builds ε ok enc (fun x => (f x).reverse) := by
  intro i j k _ hi hj
  obtain ⟨P,p,hp⟩ := hf i k (k+1) (by omega) (by omega) (by omega)
  let extra := ((Bound.const 3).times p).plus (.const 1)
  refine ⟨P.seq (.revTo k j),p.plus extra,fun x => ⟨?_,?_⟩⟩
  · rw [List.length_reverse]
    exact (hp x).1.trans (p.le_left _ _)
  intro A hA s hs hfr
  have first := (hp x).2 A hA s hs hfr.succ
  rw [hfr.get,List.append_nil] at first
  have r := Program.revTo_aux (ε := ε) (A := A) (Nat.ne_of_gt hj) (f x) s
  rw [hfr.restore] at r
  refine (first.seq r.exec).mono ((Nat.add_le_add le_rfl ?_).trans (p.le_plus extra _))
  refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
  · rw [Bound.eval_times,Bound.eval_const]
    exact Nat.mul_le_mul_left _ (hp x).1
  · simp

theorem dropClock (hf : Builds ε ok enc f) (hg : Builds ε ok enc g) :
    Builds ε ok enc (fun x => (f x).drop (g x).length) := by
  intro i j k _ hi hj
  obtain ⟨C,p,hp⟩ := hg i k (k+1) (by omega) (by omega) (by omega)
  obtain ⟨P,q,hq⟩ := hf i (k+1) (k+2) (by omega) (by omega) (by omega)
  let use := (p.times (.const 3)).plus (.const 1)
  let out := ((Bound.const 6).times q).plus (.const 2)
  let b := ((p.plus q).plus use).plus out
  refine ⟨((C.seq P).seq (.cut k)).seq (.move (k+1) j (k+2)),b,fun x => ?_⟩
  have hlen : ((f x).drop (g x).length).length ≤ q.eval (enc x).length := by
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans (hq x).1
  refine ⟨hlen.trans (((p.le_right q _).trans (Bound.le_left _ _ _)).trans (Bound.le_left _ _ _)),?_⟩
  intro A hA s hs hfr
  have c := (hp x).2 A hA s hs hfr.succ
  rw [hfr.get,List.append_nil] at c
  have f₀ := (hq x).2 A hA (s.put k (g x))
    (by rw [Store.away (Nat.ne_of_lt hi),hs]) (hfr.reserve _).succ
  rw [(hfr.reserve (g x)).get,List.append_nil] at f₀
  have r := ((c.seq f₀).seq (Program.cut_exec hfr (g x) (f x))).seq
    (Program.move_run (j := j) (k := k+2) (by omega) (by omega) (by omega)
      hfr.succ.get hfr.succ.succ.get _).exec
  have h₁ : (g x).length*(2+1)+1 ≤ use.eval (enc x).length := by
    refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
    · rw [Bound.eval_times,Bound.eval_const]
      exact Nat.mul_le_mul_right _ (hp x).1
    · simp
  have h₂ : 6*((f x).drop (g x).length).length+2 ≤ out.eval (enc x).length := by
    refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
    · rw [Bound.eval_times,Bound.eval_const]
      exact Nat.mul_le_mul_left _ hlen
    · simp
  exact r.mono ((Nat.add_le_add ((Nat.add_le_add (p.le_plus q _) h₁).trans
    (Bound.le_plus _ _ _)) h₂).trans (Bound.le_plus _ _ _))

theorem drop (hf : Builds ε ok enc f) (hn : Unary ε ok enc n) :
    Builds ε ok enc (fun x => (f x).drop (n x)) := by
  apply (hf.dropClock hn).congr
  intro x
  simp [unary]

end Builds

theorem Unary.sub (hn : Unary ε ok enc n) (hm : Unary ε ok enc m) :
    Unary ε ok enc (fun x => n x - m x) := by
  apply (Builds.drop hn hm).congr
  intro x
  simp [unary,List.drop_replicate]

theorem Builds.take (hf : Builds ε ok enc f) (hn : Unary ε ok enc n) :
    Builds ε ok enc (fun x => (f x).take (n x)) := by
  apply (hf.reverse.drop ((Unary.length hf).sub hn)).reverse.congr
  intro x
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases h : n x ≤ (f x).length
  · rw [Nat.sub_sub_self h]
  · rw [Nat.sub_eq_zero_of_le (show (f x).length ≤ n x by omega),Nat.sub_zero,List.take_length,
      List.take_of_length_le (by omega)]

end Holant.Oracle

