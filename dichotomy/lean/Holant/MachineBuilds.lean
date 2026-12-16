import Holant.MachineBounds

/-!
# Composable polynomial-time evaluators

A certificate preserves the source and every unrelated stack. It puts
its result in front of an arbitrary suffix and returns all work stacks
empty. These conditions are stable under composition. No oracle answer
is assumed off the promise. A uniform bound on output length is tracked
alongside the time bound.
-/

set_option autoImplicit false

namespace Holant.Oracle

variable {X Y : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc f g : X → Word}

/-- The source and destination precede the first free work stack. -/
def Builds (ε : Bool) (ok : Answer → Prop) (enc f : X → Word) : Prop :=
  ∀ i j k : ℕ, i ≠ j → i < k → j < k →
  ∃ (P : Program ε) (p : Bound), ∀ x : X,
    (f x).length ≤ p.eval (enc x).length ∧ ∀ A, ok A → ∀ s : Store,
      s i = enc x → Fresh s k →
      P.Exec A s (s.put j (f x ++ s j)) (p.eval (enc x).length)

/-- Certified ordinary computations. -/
abbrev Computes (enc f : X → Word) := Builds false (fun _ => True) enc f

namespace Builds

theorem implementation (h : Builds ε ok enc f) :
    ∃ (M : Machine ε) (p : Bound), ∀ A, ok A →
      ∀ x, M.Within A (enc x) [] (f x) (p.eval (enc x).length) := by
  obtain ⟨P,p,hp⟩ := h 1 0 2 (by decide) (by decide) (by decide)
  refine ⟨P.compile 0,p,fun A hA x => ?_⟩
  have hfr : Fresh (Store.initial (enc x)) 2 := by
    intro i hi
    simp [Store.initial,show i ≠ 1 by omega]
  exact Program.Exec.within 0 ((hp x).2 A hA _ rfl hfr) (by simp [Store.initial])

theorem inFP (h : Builds false ok enc f) (legal : ok blank) : InFP enc f := by
  obtain ⟨M,p,hM⟩ := h.implementation
  exact ⟨M,p,hM blank legal⟩

theorem reduces {e t : Y → Word} {a : Word → Word}
    (h : Builds true (Matches e t) id a) : Reduces a e t := h.implementation

theorem length (h : Builds ε ok enc f) : PolyCost (fun x => (enc x).length)
    (fun x => (f x).length) := by
  obtain ⟨_,p,hp⟩ := h 1 0 2 (by decide) (by decide) (by decide)
  exact ⟨p,fun x => (hp x).1⟩

theorem pullback (h : Builds ε ok enc f) (a : Y → X) :
    Builds ε ok (fun y => enc (a y)) (fun y => f (a y)) := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := h i j k hij hi hj
  exact ⟨P,p,fun y => hp (a y)⟩

theorem congr (h : Builds ε ok enc f) (e : ∀ x, f x = g x) : Builds ε ok enc g :=
  funext e ▸ h

theorem strengthen {ok' : Answer → Prop} (h : Builds ε ok enc f)
    (h₀ : ∀ A, ok' A → ok A) : Builds ε ok' enc f := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := h i j k hij hi hj
  exact ⟨P,p,fun x => ⟨(hp x).1,fun A hA => (hp x).2 A (h₀ A hA)⟩⟩

theorem const (enc : X → Word) (w : Word) :
    Builds ε ok enc (fun _ => w) := by
  intro i j k _ _ _
  refine ⟨.emit j w,.const w.length,fun x => ?_⟩
  rw [Bound.eval_const]
  exact ⟨le_rfl,fun _ _ s _ _ => (Program.emit_run j w s).exec⟩

theorem append (hf : Builds ε ok enc f) (hg : Builds ε ok enc g) :
    Builds ε ok enc (fun x => f x ++ g x) := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := hf i j k hij hi hj
  obtain ⟨Q,q,hq⟩ := hg i j k hij hi hj
  refine ⟨Q.seq P,q.plus p,fun x => ⟨?_,?_⟩⟩
  · rw [List.length_append,Nat.add_comm]
    exact (Nat.add_le_add (hq x).1 (hp x).1).trans (q.le_plus p _)
  · intro A hA s hs hfr
    have eg := (hq x).2 A hA s hs hfr
    have ef := (hp x).2 A hA _ (by rw [Store.away hij,hs]) (hfr.put hj (g x ++ s j))
    simpa only [Store.here, Store.put_put, List.append_assoc] using
      (eg.seq ef).mono (q.le_plus p _)

private theorem flat_length (w : Bool → Word) (x : Word) :
    (x.flatMap w).length ≤ (w false).length*x.length + (w true).length*x.length := by
  induction x with
  | nil => simp
  | cons b x ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    cases b <;> omega

theorem substitution (enc : X → Word) (w : Bool → Word) :
    Builds ε ok enc (fun x => (enc x).flatMap w) := by
  intro i j k hij hi hj
  refine ⟨.substitute i j k w,⟨6+((w false).length+(w true).length),1⟩,fun x => ?_⟩
  have h := flat_length w (enc x)
  have he : 6*(enc x).length + ((enc x).flatMap w).length + 2 ≤
      Bound.eval ⟨6+((w false).length+(w true).length),1⟩ (enc x).length := by
    simp only [Bound.eval,pow_one,Nat.add_mul,Nat.mul_succ]
    omega
  refine ⟨(show ((enc x).flatMap w).length ≤ _ from by omega).trans he,?_⟩
  intro A _ s hs hfr
  have r := Program.substitute_run (ε := ε) (A := A) hij
    (Nat.ne_of_gt hi) (Nat.ne_of_gt hj) w hfr.get
  rw [hs] at r
  exact r.exec.mono he

theorem identity (enc : X → Word) : Builds ε ok enc enc := by
  apply (substitution (ε := ε) (ok := ok) enc (fun b => [b])).congr
  intro x
  induction enc x <;> simp_all

theorem compose (h : Builds ε ok enc f) (hg : Builds ε ok f g) :
    Builds ε ok enc g := by
  intro i j k hij hi hj
  obtain ⟨P,p,hp⟩ := h i k (k+1) (Nat.ne_of_lt hi) (by omega) (by omega)
  obtain ⟨Q,q,hq⟩ := hg k j (k+1)
    (Nat.ne_of_gt hj) (by omega) (by omega)
  refine ⟨(P.seq Q).seq (.erase k), (p.plus (q.after p)).plus (((Bound.const 2).times p).plus (.const 1)), ?_⟩
  intro x
  have hq' := q.le_after_of_le p (hp x).1
  refine ⟨(((hq x).1.trans hq').trans (p.le_right (q.after p) _)).trans (Bound.le_left _ _ _),?_⟩
  intro A hA s hs hfr
  have ep := (hp x).2 A hA s hs hfr.succ
  rw [hfr.get,List.append_nil] at ep
  have eq := (hq x).2 A hA (s.put k (f x)) Store.here (hfr.reserve _)
  rw [Store.away (Nat.ne_of_lt hj)] at eq
  have r := (ep.seq (eq.mono hq')).seq (Program.erase_run k _).exec
  rw [Store.away (Nat.ne_of_gt hj),Store.here,Store.commute (Nat.ne_of_lt hj),
      Store.put_put,hfr.restore] at r
  refine r.mono ((Nat.add_le_add (p.le_plus (q.after p) _) ?_).trans (Bound.le_plus _ _ _))
  refine (Nat.add_le_add ?_ ?_).trans (Bound.le_plus _ _ _)
  · rw [Bound.eval_times,Bound.eval_const]
    exact Nat.mul_le_mul_left _ (hp x).1
  · simp

theorem map (h : Builds ε ok enc f) (w : Bool → Word) :
    Builds ε ok enc (fun x => (f x).flatMap w) :=
  h.compose (substitution f w)

end Builds

theorem Computes.inFP (h : Computes enc f) : InFP enc f := Builds.inFP h trivial

end Holant.Oracle

