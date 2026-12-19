import Holant.ClassicalRouteCycleDisplay

/-! A closed pure path has length divisible by the primitive period of
its formal stream. The period may depend on the graph, so the path power
used for a bounded-order conclusion need not include that period. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem Travel.counted (g : W.Travel f x y M) : ∃ n : ℕ, CountedTravel W f x y M n := by
  induction g with
  | refl => exact ⟨0,.start _⟩
  | cons h _ ih => obtain ⟨n,g⟩ := ih; exact ⟨n+1,g.prepend h⟩

omit [DecidableEq D] in
theorem CountedTravel.hit {n : ℕ} (g : CountedTravel W f x y M n) : W.hit f x ↔ W.hit f y := by
  induction g with
  | start => rfl
  | next _ g ih => exact ih.trans g.hit

variable (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

include H he in
theorem CountedTravel.trace_shift {n : ℕ} (g : CountedTravel W f x y M n)
    (hx : ¬ W.hit f x) (hy : ¬ W.hit f y) :
    Unregistered.trace hf hs ⟨y,hy⟩ = fun k => Unregistered.trace hf hs ⟨x,hx⟩ (k+n) := by
  induction g with
  | start => rfl
  | next s t ih =>
    have hb := mt t.hit.mp hy
    refine (Unregistered.trace_tail (he := he) hf hs H (a := ⟨_,hb⟩) (b := ⟨_,hy⟩) t).trans
      (funext fun k => ?_)
    simpa only [Nat.add_assoc,Nat.add_comm 1] using congrFun (ih hb) (k+1)

namespace Unregistered

def ReturnsAt (a : W.Unregistered f) (n : ℕ) : Prop :=
  0 < n ∧ ∀ k, trace hf hs a (k+n) = trace hf hs a k

include he H in
theorem exists_primitive (hr : W.Recurrent f) (a : W.Unregistered f) : ∃ n, ReturnsAt hf hs a n := by
  obtain ⟨n,hn,h⟩ := periodic_lists (he := he) hf hs H hr
  exact ⟨n,hn,h a⟩

def primitive (hr : W.Recurrent f) (a : W.Unregistered f) : ℕ :=
  Nat.find (exists_primitive (he := he) H hf hs hr a)

theorem primitive_spec (hr : W.Recurrent f) (a : W.Unregistered f) :
    ReturnsAt hf hs a (primitive (he := he) H hf hs hr a) := Nat.find_spec _

theorem repeat_primitive (hr : W.Recurrent f) (a : W.Unregistered f) (k q : ℕ) :
    trace hf hs a (k + primitive (he := he) H hf hs hr a * q) = trace hf hs a k := by
  have hp := (primitive_spec (he := he) H hf hs hr a).2
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]

theorem primitive_dvd (hr : W.Recurrent f) (a : W.Unregistered f) (n : ℕ)
    (h : ∀ k, trace hf hs a (k+n) = trace hf hs a k) : primitive (he := he) H hf hs hr a ∣ n := by
  let l := primitive (he := he) H hf hs hr a
  have hp := primitive_spec (he := he) H hf hs hr a
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra hz
  have hn : ReturnsAt hf hs a (n%l) := by
    refine ⟨Nat.pos_of_ne_zero hz,fun k => ?_⟩
    have hk := h k
    rw [← Nat.mod_add_div n l,← Nat.add_assoc,repeat_primitive (he := he) H hf hs hr a] at hk
    exact hk
  have e : l ≤ n%l := Nat.find_min' (exists_primitive (he := he) H hf hs hr a) hn
  exact (Nat.not_lt_of_ge e) (Nat.mod_lt _ hp.1)

theorem primitive_display (hr : W.Recurrent f) (a : W.Unregistered f) :
    let l := primitive (he := he) H hf hs hr a
    ∃ s : Schedule W he (formalAt a.val) (formalAt a.val), s.size = l ∧ s.follows (trace hf hs a) 0 := by
  let l := primitive (he := he) H hf hs hr a
  have hl := primitive_spec (he := he) H hf hs hr a
  obtain ⟨M,hM⟩ := trace_path hf hs a l
  rcases hM.on_trace (he := he) H hf hs a.property with ⟨hz,_⟩|⟨s,hs',ht,_⟩
  · exact (Nat.ne_of_gt hl.1 hz).elim
  have e : formalAt ((next hf hs)^[l] a).val = formalAt a.val := by
    simpa only [Nat.zero_add,trace,Function.iterate_zero,id_eq] using hl.2 0
  have h : ∃ s : Schedule W he (formalAt a.val) (formalAt ((next hf hs)^[l] a).val),
      s.size = l ∧ s.follows (trace hf hs a) 0 := ⟨s,hs',ht⟩
  exact e ▸ h

end Unregistered

theorem CountedTravel.period_dvd {n : ℕ} {T : Op (SpaceAt x)} (hr : W.Recurrent f)
    (g : CountedTravel W f x x T n) (hx : ¬ W.hit f x) :
    Unregistered.primitive (he := he) H hf hs hr ⟨x,hx⟩ ∣ n := by
  apply Unregistered.primitive_dvd
  intro k
  exact (congrFun (g.trace_shift (he := he) H hf hs hx hx) k).symm

end Holant.Pauli.Sites.Selection
