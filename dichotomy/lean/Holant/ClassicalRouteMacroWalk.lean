import Holant.ClassicalRoutePrimitive
import Holant.ClassicalRouteWords

/-! Every closed pure history is a row of the repeated display at its
primitive cut. The repetition count is measured in periods, so the graph
size contributes no extra multiplier to the ensuing loop equation. -/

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
  (H : Pauli.Physical S) (hf : W.Flat f)

theorem wordReading_start_congr {clock : ℕ → W.Formal} {k l n : ℕ}
    (h : ∀ i, clock (k+i) = clock (l+i)) {x y : W.Point} {A : Transfer (D := D)} :
    WordReading (he := he) H hf clock k n x y A ↔ WordReading (he := he) H hf clock l n x y A := by
  induction n generalizing y A with
  | zero => rfl
  | succ n ih =>
    simp only [WordReading,ih,h n,Nat.add_assoc,h (n+1)]

theorem Schedule.walk_word {clock : ℕ → W.Formal} {x : W.Formal} (s : Schedule W he x x)
    (h : s.follows clock 0) (hperiod : ∀ k, clock (k+s.size) = clock k)
    {a b : Labels x} {n : ℕ} {A : Transfer (D := D)} (hn : 0 < n) :
    walk (s.rows H hf).relation n a b A ↔
      WordReading (he := he) H hf clock 0 (s.size*n) (pointAt x a) (pointAt x b) A := by
  have hpow (k m : ℕ) : clock (k+s.size*m) = clock k := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,hperiod,ih]
  have hshift (n : ℕ) : ∀ j, clock (0+s.size*n+j) = clock (0+j) := by
    intro j
    rw [Nat.zero_add,Nat.zero_add,Nat.add_comm (s.size*n),hpow]
  have hstart := (s.follows_ends h).1
  induction n generalizing b A with
  | zero => omega
  | succ n ih =>
    by_cases heq : n = 0
    · subst n
      rw [walk_one,Nat.mul_one]
      exact s.relation_of_word H hf h
    rw [Nat.mul_succ,wordReading_append H hf]
    constructor
    · rintro ⟨j,B,E,hB,hE,rfl⟩
      exact ⟨pointAt x j,B,E,(ih (Nat.pos_of_ne_zero heq)).mp hB,
        (wordReading_start_congr H hf (hshift n)).mpr ((s.relation_of_word H hf h).mp hE),rfl⟩
    rintro ⟨z,B,E,hB,hE,rfl⟩
    have hz := (wordReading_end H hf (Nat.mul_pos s.size_pos (Nat.pos_of_ne_zero heq)) hB).trans
      ((hpow 0 n).trans hstart)
    obtain ⟨j,rfl⟩ := pointAt_of_formal hz
    exact ⟨j,B,E,(ih (Nat.pos_of_ne_zero heq)).mpr hB,
      (s.relation_of_word H hf h).mpr ((wordReading_start_congr H hf (hshift n)).mp hE),rfl⟩

variable (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) (hr : W.Recurrent f)

theorem CountedTravel.at_cut {a : W.Unregistered f} {M : Op (SpaceAt a.val)} {n : ℕ}
    (g : CountedTravel W f a.val a.val M n) (hn : 0 < n)
    (s : Schedule W he (formalAt a.val) (formalAt a.val))
    (hsize : s.size = Unregistered.primitive (he := he) H hf hs hr a)
    (hword : s.follows (Unregistered.trace hf hs a) 0) :
    ∃ m : ℕ, 0 < m ∧ n = s.size*m ∧
      walk (s.rows H hf).relation m (sectorAt a.val) (sectorAt a.val) (W.liftMap M) := by
  obtain ⟨m,hm⟩ := g.period_dvd (he := he) H hf hs hr a.property
  rw [← hsize] at hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun hz => hn.ne' (by simpa only [hz,Nat.mul_zero] using hm))
  obtain ⟨t,ht,ht',hR⟩ := (g.on_trace (he := he) H hf hs a.property).resolve_left (by rintro ⟨hz,_⟩; omega)
  have htr := (t.relation_of_word H hf ht').mp hR
  rw [ht,hm] at htr
  have hp := (Unregistered.primitive_spec (he := he) H hf hs hr a).2
  rw [← hsize] at hp
  exact ⟨m,hm',hm,(s.walk_word H hf hword hp hm').mpr htr⟩

end Holant.Pauli.Sites.Selection
