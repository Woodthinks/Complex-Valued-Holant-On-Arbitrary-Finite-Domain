import Holant.MachineIteration
/-!
# Repetition and input-length clocks
An explicit clock permits variable repetition of an independently computed
word. In particular, every polynomial envelope in the bit model can be
materialized as a unary word. No instruction has direct access to a length.
-/
set_option autoImplicit false
namespace Holant.Oracle
def copies (w : Word) : ℕ → Word
  | 0 => []
  | n+1 => w ++ copies w n
@[simp] theorem copies_length (w : Word) (n : ℕ) : (copies w n).length = n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]
theorem copies_add (w : Word) (n m : ℕ) :
    copies w (n+m) = copies w n ++ copies w m := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]
theorem copies_mul (w : Word) (n m : ℕ) :
    copies (copies w m) n = copies w (n*m) := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,ih,Nat.succ_mul,Nat.add_comm,copies_add]
variable {ε : Bool} {A : Answer} {P : Program ε}
namespace Program
theorem replicate_exec {s : Store} {k i j m : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (hfr : Fresh s k) (w x : Word)
    (step : ∀ t : Store, t i = s i → Fresh t (k+1) → P.Exec A t (t.put j (x ++ t j)) m) :
    (loop k (fun _ => (pop k).seq P)).Exec A (s.put k w)
      (s.put j (copies x w.length ++ s j)) (w.length*((1+m)+1)+1) := by
  let val := fun n : ℕ => copies x n ++ s j
  let state := fun n : ℕ => (s.put k (w.drop n)).put j (val n)
  have h₀ : state 0 = s.put k w := by
    simp only [state,val,copies,List.drop_zero,List.nil_append]
    simpa [Nat.ne_of_lt hj] using @Store.same (s.put k w) j
  have he : state w.length = s.put j (copies x w.length ++ s j) := by
    simp only [state,val,List.drop_length,hfr.restore]
  rw [← h₀, ← he]
  refine drive k _ state w.length _ ?_ ?_
  · simp [state,Nat.ne_of_gt hj]
  · intro n hn
    have hr : state n k = w[n] :: w.drop (n+1) := by
      simp only [state,Store.away (Nat.ne_of_gt hj),Store.here,List.drop_eq_getElem_cons hn]
    refine ⟨w[n],by rw [hr]; rfl,?_⟩
    let t := (s.put k (w.drop (n+1))).put j (val n)
    have hp : (pop (ε := ε) k).Run A (state n) t 1 := by
      have e := run_pop (ε := ε) (A := A) (state n) k
      rw [hr,List.tail_cons] at e
      unfold state at e
      rw [Store.commute (Nat.ne_of_lt hj),Store.put_put] at e
      exact e
    have h := step t (by simp [t,hij,Nat.ne_of_lt hi])
      ((hfr.reserve _).put (by omega) _)
    have et : t.put j (x ++ t j) = state (n+1) := by
      simp [t,state,val,copies,List.append_assoc]
    rw [et] at h
    exact hp.exec.seq h
end Program
namespace Builds
variable {X : Type} {ok : Answer → Prop} {enc f clock : X → Word}
theorem repeatWith (hc : Builds ε ok enc clock) (hf : Builds ε ok enc f) :
    Builds ε ok enc (fun a => copies (f a) (clock a).length) := by
  intro i j k hij hi hj
  obtain ⟨C,p,hp⟩ := hc i k (k+1) (by omega) (by omega) (by omega)
  obtain ⟨P,q,hq⟩ := hf i j (k+1) hij (by omega) (by omega)
  let step := ((Bound.const 1).plus q).plus (.const 1)
  let bound := p.plus ((p.times step).plus (.const 1))
  refine ⟨C.seq (.loop k (fun _ => (Program.pop k).seq P)),bound,fun a => ?_⟩
  have htime : p.eval (enc a).length +
      ((clock a).length * ((1 + q.eval (enc a).length)+1)+1) ≤ bound.eval (enc a).length := by
    refine (Nat.add_le_add le_rfl ?_).trans (Bound.le_plus _ _ _)
    refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
    · rw [Bound.eval_times]
      apply Nat.mul_le_mul (hp a).1
      refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
      · simpa only [Bound.eval_const] using ((Bound.const 1).le_plus q (enc a).length)
      · simp
    · simp
  constructor
  · rw [copies_length]
    have m := Nat.mul_le_mul_left (clock a).length
      ((hq a).1.trans (show q.eval (enc a).length ≤ 1 + q.eval (enc a).length + 1 by omega))
    exact m.trans (le_trans (by omega) htime)
  · intro A hA s hs hfr
    have c := (hp a).2 A hA s hs hfr.succ
    rw [hfr.get,List.append_nil] at c
    have step' := Program.replicate_exec (P := P) (A := A) (m := q.eval (enc a).length)
      hi hj hij hfr (clock a) (f a) (fun t h fr => (hq a).2 A hA _ (h.trans hs) fr)
    exact (c.seq step').mono htime
theorem repeat_pow (hf : Builds ε ok enc f) (d : ℕ) :
    Builds ε ok enc (fun a => copies (f a) (((enc a).length+1)^d)) := by
  induction d with
  | zero => simpa [copies] using hf
  | succ d ih =>
    apply (((identity (ε := ε) (ok := ok) enc).append (const enc [false])).repeatWith ih).congr
    intro a
    simp only [List.length_append,List.length_cons,List.length_nil,copies_mul,pow_succ']
theorem repeat_bound (hf : Builds ε ok enc f) (p : Bound) :
    Builds ε ok enc (fun a => copies (f a) (p.eval (enc a).length)) := by
  apply ((const enc (List.replicate p.coeff false)).repeatWith (hf.repeat_pow p.degree)).congr
  intro a
  simp [copies_mul,Bound.eval]
theorem unary_clock (enc : X → Word) (p : Bound) (b : Bool) :
    Builds ε ok enc (fun x => List.replicate (p.eval (enc x).length) b) := by
  apply ((const enc [b]).repeat_bound p).congr
  intro x
  induction p.eval (enc x).length with
  | zero => rfl
  | succ n ih => rw [copies,ih,List.replicate_succ]; rfl
end Builds
end Holant.Oracle

