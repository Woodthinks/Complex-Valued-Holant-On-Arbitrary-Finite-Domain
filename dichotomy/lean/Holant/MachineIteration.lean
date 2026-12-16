import Holant.MachineQuery

/-!
# Bounded iteration

An iteration certificate consists of a word whose length gives the
iteration count, a seed, a uniform program on the reachable consecutive
pairs, and a polynomial bound on intermediate lengths. All three programs
may use the same promise oracle. The step receives the current word,
not the index or any extra advice.
-/

set_option autoImplicit false

namespace Holant.Oracle

variable {ε : Bool} {A : Answer} {P : Program ε}

namespace Program

/-- Exact loop invariant at all clock ticks. -/
theorem drive (i : ℕ) (body : Bool → Program ε) (s : ℕ → Store) (count m : ℕ)
    (done : s count i = [])
    (advance : ∀ t < count, ∃ b, (s t i).head? = some b ∧
      (body b).Exec A (s t) (s (t+1)) m) :
    (loop i body).Exec A (s 0) (s count) (count*(m+1)+1) := by
  induction count generalizing s with
  | zero => simpa using (loop_done (A := A) i body done).exec
  | succ n ih =>
    obtain ⟨b,hb,h⟩ := advance 0 (Nat.zero_lt_succ _)
    have tail := ih (fun k => s (k+1)) done (fun t ht => advance _ (Nat.succ_lt_succ ht))
    have run := exec_loop i body hb h tail
    rw [Nat.succ_mul, show n*(m+1)+(m+1)+1 = 1+(m+(n*(m+1)+1)) by omega]
    exact run

def pair (s : Store) (k : ℕ) (clock current : Word) : Store :=
  (s.put k clock).put (k+1) current

@[simp] theorem pair_clock (s : Store) (k : ℕ) (w x : Word) :
    pair s k w x k = w := by simp [pair]

@[simp] theorem pair_current (s : Store) (k : ℕ) (w x : Word) :
    pair s k w x (k+1) = x := by simp [pair]

def advance (k : ℕ) (P : Program ε) : Program ε :=
  (((pop k).seq P).seq (erase (k+1))).seq (move (k+2) (k+1) (k+3))

theorem advance_exec {s : Store} {k m : ℕ} (hfr : Fresh s k) (b : Bool) (w x y : Word)
    (step : P.Exec A (pair s k w x) ((pair s k w x).put (k+2) y) m) :
    (advance k P).Exec A (pair s k (b::w) x) (pair s k w y)
      (1+m+(2*x.length+1)+(6*y.length+2)) := by
  have hp : (pop (ε := ε) k).Run A (pair s k (b::w) x) (pair s k w x) 1 := by
    have h := run_pop (ε := ε) (A := A) (pair s k (b::w) x) k
    rw [pair_clock,List.tail_cons] at h
    unfold pair at h ⊢
    rw [Store.commute (i := k+1) (j := k) (by omega),Store.put_put] at h
    exact h
  have h₀ := hfr.reserve w
  have he : (erase (ε := ε) (k+1)).Run A ((pair s k w x).put (k+2) y)
      ((s.put k w).put (k+2) y) (2*x.length+1) := by
    have h := erase_run (ε := ε) (A := A) (k+1) ((pair s k w x).put (k+2) y)
    rw [Store.away (show k+1 ≠ k+2 by omega),pair_current] at h
    unfold pair at h ⊢
    rw [Store.commute (i := k+2) (j := k+1) (by omega),Store.put_put,h₀.restore] at h
    exact h
  have hm := move_run (ε := ε) (A := A) (i := k+2) (j := k+1) (k := k+3)
    (by omega) (by omega) (by omega) h₀.succ.get h₀.succ.succ.get y
  rw [h₀.get,List.append_nil] at hm
  exact ((hp.exec.seq step).seq he.exec).seq hm.exec

def cycle (k : ℕ) (P : Program ε) : Program ε := loop k (fun _ => advance k P)

theorem cycle_exec {s : Store} {k m L : ℕ} (hfr : Fresh s k) (w : Word) (x : ℕ → Word)
    (size : ∀ t ≤ w.length, (x t).length ≤ L)
    (step : ∀ t < w.length, ∀ mem : Store, mem (k+1) = x t → Fresh mem (k+2) →
      P.Exec A mem (mem.put (k+2) (x (t+1))) m) :
    (cycle k P).Exec A (pair s k w (x 0)) (s.put (k+1) (x w.length))
      (w.length*((1+m+(2*L+1)+(6*L+2))+1)+1) := by
  let states := fun t : ℕ => pair s k (w.drop t) (x t)
  have h : (cycle k P).Exec A (states 0) (states w.length)
      (w.length*((1+m+(2*L+1)+(6*L+2))+1)+1) := by
    refine drive k _ states w.length _ (by simp [states]) ?_
    intro t ht
    let tail := w.drop (t+1)
    have hw : w.drop t = w[t] :: tail := List.drop_eq_getElem_cons ht
    have hs : states t = pair s k (w[t]::tail) (x t) := by simp only [states,hw]
    refine ⟨w[t],by rw [hs,pair_clock]; rfl,?_⟩
    rw [hs]
    have q := step t ht (pair s k tail (x t)) (pair_current _ _ _ _)
      ((hfr.reserve tail).reserve (x t))
    have e := advance_exec hfr w[t] tail (x t) (x (t+1)) q
    refine e.mono ?_
    have hl := size t (Nat.le_of_lt ht)
    have hr := size (t+1) ht
    omega
  simpa only [states,pair,List.drop_zero,List.drop_length,hfr.restore] using h

end Program

variable {X : Type} {ok : Answer → Prop} {enc clock : X → Word}

namespace Builds

/-- The set of input-step pairs used by a loop. -/
abbrev Stage (clock : X → Word) := (x : X) × Fin (clock x).length

def loopCost (p q b l : Bound) (n : ℕ) : ℕ :=
  p.eval n + q.eval n +
  (p.eval n * ((1 + b.eval n + (2*l.eval n+1) + (6*l.eval n+2))+1) + 1) +
  (6*l.eval n+2)

theorem loopCost_poly (p q b l : Bound) :
    PolyCost (fun n => n) (loopCost p q b l) := by
  have hb (a : Bound) : PolyCost (fun n => n) a.eval := ⟨a,fun _ => le_rfl⟩
  have hc := PolyCost.const (fun n : ℕ => n)
  have h₂ := ((hc 2).mul (hb l)).add (hc 1)
  have h₆ := ((hc 6).mul (hb l)).add (hc 2)
  have hs := ((((hc 1).add (hb b)).add h₂).add h₆).add (hc 1)
  exact (((hb p).add (hb q)).add (((hb p).mul hs).add (hc 1))).add h₆

/-- Polynomial-time bounded iteration with an invariant on intermediate lengths.
The step program is only required on the actual words reached at ticks of
the given clock. -/
theorem iterate (x : X → ℕ → Word)
    (hc : Builds ε ok enc clock)
    (hs : Builds ε ok enc (fun a => x a 0))
    (step : Builds ε ok
      (fun a : Stage clock => x a.1 a.2.val)
      (fun a => x a.1 (a.2.val+1)))
    (size : ∃ l : Bound, ∀ a, ∀ t ≤ (clock a).length,
      (x a t).length ≤ l.eval (enc a).length) :
    Builds ε ok enc (fun a => x a (clock a).length) := by
  intro i j k hij hi hj
  obtain ⟨C,p,hp⟩ := hc i k (k+1) (by omega) (by omega) (by omega)
  obtain ⟨S,q,hq⟩ := hs i (k+1) (k+2) (by omega) (by omega) (by omega)
  obtain ⟨B,r,hr⟩ := step (k+1) (k+2) (k+3) (by omega) (by omega) (by omega)
  obtain ⟨l,hl⟩ := size
  let b := r.after l
  obtain ⟨p',hp'⟩ := loopCost_poly p q b l
  refine ⟨(((C.seq S).seq (Program.cycle k B)).seq (.move (k+1) j (k+2))),
    l.plus p',fun a => ⟨(hl a _ le_rfl).trans (l.le_left p' _),?_⟩⟩
  intro A hA s hsi hfr
  have c := (hp a).2 A hA s hsi hfr.succ
  rw [hfr.get,List.append_nil] at c
  have d := (hq a).2 A hA (s.put k (clock a))
    (by rw [Store.away (Nat.ne_of_lt hi),hsi]) (hfr.reserve _).succ
  rw [(hfr.reserve (clock a)).get,List.append_nil] at d
  have cyc := Program.cycle_exec (P := B) (A := A) (m := b.eval (enc a).length) hfr
    (clock a) (x a) (hl a) (by
      intro t ht mem he hm
      have u := (hr ⟨a,⟨t,ht⟩⟩).2 A hA mem he hm.succ
      rw [hm.get,List.append_nil] at u
      exact u.mono (r.le_after_of_le l (hl a t (Nat.le_of_lt ht))))
  have m := Program.move_run (ε := ε) (A := A) (i := k+1) (j := j) (k := k+2)
    (by omega) (by omega) (by omega) hfr.succ.get hfr.succ.succ.get (x a (clock a).length)
  have h := ((c.seq d).seq cyc).seq m.exec
  refine h.mono (le_trans ?_ ((hp' (enc a).length).trans (l.le_right _ _)))
  unfold loopCost
  refine Nat.add_le_add (Nat.add_le_add le_rfl ?_) ?_
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hp a).1) _
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hl a _ le_rfl)) _

end Builds

end Holant.Oracle

