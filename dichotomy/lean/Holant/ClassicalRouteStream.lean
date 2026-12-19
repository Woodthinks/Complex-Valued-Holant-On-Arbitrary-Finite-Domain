import Holant.ClassicalRouteFormalHistory
import Holant.ClassicalScanNonbacktracking

/-! The forward lists of formal positions are determined by the initial
sector. Recurrent pure visits give every such list a predecessor, so the
shift permutes the finite collection of lists. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem CountedTravel.prepend (g : W.Leap f x y M) {T : Matrix (SpaceAt y) (SpaceAt z) ℂ}
    {n : ℕ} (h : CountedTravel W f y z T n) :
    CountedTravel W f x z (M*T) (n+1) := by
  induction h with
  | start => simpa only [Matrix.mul_one,Matrix.one_mul] using (CountedTravel.start x).next g
  | next h t ih => rw [← Matrix.mul_assoc]; exact ih.next t

omit [DecidableEq D] in
theorem Travel.last_step (h : W.Travel f x y M) :
    x = y ∨ ∃ z A, W.Leap f z y A := by
  induction h with
  | refl => exact .inl rfl
  | cons g _ ih =>
    rcases ih with rfl|h
    · exact .inr ⟨_,_,g⟩
    exact .inr h

omit [DecidableEq D] in
theorem Leap.start_rank (g : W.Leap f x y M) : 1 < (W.pointSpace x).rank := by
  cases g with
  | pair u a c hr i j h Q e =>
    change 1 < (W.firstSpace u i a).rank
    rw [firstSpace_rank,pow_two]
    exact h.1.trans_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)

omit [DecidableEq D] in
theorem Leap.reversed_points (g : W.Leap f x y M) :
    ∃ T, W.Leap f (W.peer y) (W.peer x) T := by
  cases g with
  | pair u a c hr i j h Q e =>
    have eq := e.reverse.end_eq
    rw [eq]
    obtain ⟨P⟩ := h.flip.extract
    obtain ⟨T,ht⟩ := to_peer (W.point u a i)
    exact ⟨_,.pair u a c hr j i h.flip P ht⟩

omit [DecidableEq D] in
theorem CountedTravel.reversed_points {n : ℕ} (g : CountedTravel W f x y M n) :
    ∃ T, CountedTravel W f (W.peer y) (W.peer x) T n := by
  induction g with
  | start => exact ⟨1,.start _⟩
  | next s t ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨T,hT⟩ := t.reversed_points
    exact ⟨T*M,hM.prepend hT⟩

omit [DecidableEq D] in
theorem formal_peer (x : W.Point) :
    formalAt (W.peer x) = W.oppositeFormal he (formalAt x) := by
  obtain ⟨M,h⟩ := to_peer x
  exact congrArg formalAt (h.indices he).symm

omit [DecidableEq D] in
theorem oppositeFormal_ne_self (x : W.Formal) : W.oppositeFormal he x ≠ x :=
  fun heq => N.free x.1 (congrArg Sigma.fst heq)

theorem no_reflection {K : Type} (rev : K → K) (s : ℕ → K)
    (h₀ : ∀ n, rev (s n) ≠ s n) (h₁ : ∀ n, rev (s n) ≠ s (n+1)) :
    ¬ ∃ c : ℕ, ∀ n ≤ c, s n = rev (s (c-n)) := by
  rintro ⟨c,h⟩
  let n := c / 2
  have hle : n ≤ c := Nat.div_le_self _ _
  have e := h n hle
  rcases Nat.mod_two_eq_zero_or_one c with he|ho
  · have q : c - n = n := by unfold n; omega
    rw [q] at e
    exact h₀ n e.symm
  · have q : c - (n+1) = n := by unfold n; omega
    have e' := h (n+1) (by unfold n; omega)
    rw [q] at e'
    exact h₁ n e'.symm

abbrev Unregistered (W : N.Selection) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ) :=
  {x : W.Point // ¬W.hit f x}

namespace Unregistered

variable (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

include hf hs in
theorem successor (a : W.Unregistered f) :
    ∃ b : W.Unregistered f, ∃ M, W.Leap f a.val b.val M := by
  obtain ⟨b,M,h⟩ := leap_at hf hs a.val a.property
  exact ⟨⟨b,mt h.hit.mpr a.property⟩,M,h⟩

def next (a : W.Unregistered f) : W.Unregistered f := (successor hf hs a).choose

theorem next_step (a : W.Unregistered f) :
    ∃ M, W.Leap f a.val (next hf hs a).val M := (successor hf hs a).choose_spec

include hf hs in
theorem predecessor (hr : W.Recurrent f) (a : W.Unregistered f) :
    ∃ b : W.Unregistered f, ∃ M, W.Leap f b.val a.val M := by
  obtain ⟨b,M,h⟩ := successor hf hs a
  obtain ⟨T,hT⟩ := hr _ _ a.property _ h
  rcases hT.last_step with e|⟨c,P,hP⟩
  · have k : ∃ L, W.Leap f a.val b.val L := ⟨M,h⟩
    rw [e] at k
    exact ⟨a,k⟩
  · exact ⟨⟨c,mt hP.hit.mp a.property⟩,P,hP⟩

def trace (a : W.Unregistered f) (n : ℕ) : W.Formal :=
  formalAt ((next hf hs)^[n] a).val

theorem trace_path (a : W.Unregistered f) (n : ℕ) :
    ∃ M, CountedTravel W f a.val ((next hf hs)^[n] a).val M n := by
  induction n with
  | zero => simpa only [Function.iterate_zero, id_eq] using
      (show ∃ M, CountedTravel W f a.val a.val M 0 from ⟨1,.start _⟩)
  | succ n ih =>
    obtain ⟨M,h⟩ := ih
    obtain ⟨T,hT⟩ := next_step hf hs ((next hf hs)^[n] a)
    rw [Function.iterate_succ_apply']
    exact ⟨M*T,h.next hT⟩

include he in
theorem trace_tail (H : Pauli.Physical S)
    {a b : W.Unregistered f} {M : Matrix (SpaceAt a.val) (SpaceAt b.val) ℂ}
    (g : W.Leap f a.val b.val M) :
    trace hf hs b = fun n => trace hf hs a (n+1) := by
  funext n
  obtain ⟨_,h⟩ := trace_path hf hs b n
  obtain ⟨_,k⟩ := trace_path hf hs a (n+1)
  exact (h.prepend g).same_formal (he := he) H hf g.start_rank k

abbrev Lists := Set.range (trace hf hs)

include he in
def shift (H : Pauli.Physical S) (a : Lists hf hs) : Lists hf hs := by
  use fun n => a.val (n+1)
  obtain ⟨x,ht⟩ := a.property
  obtain ⟨M,h⟩ := next_step hf hs x
  exact ⟨next hf hs x,(trace_tail (he := he) hf hs H h).trans
    (congrArg (fun t : ℕ → W.Formal => fun n => t (n+1)) ht)⟩

theorem shift_surjective (H : Pauli.Physical S) (hr : W.Recurrent f) :
    Function.Surjective (shift (he := he) hf hs H) := by
  intro a
  obtain ⟨x,heq⟩ := a.property
  obtain ⟨b,_,h⟩ := predecessor hf hs hr x
  refine ⟨⟨trace hf hs b,b,rfl⟩,Subtype.ext ?_⟩
  exact (trace_tail (he := he) hf hs H h).symm.trans heq

def shiftPerm (H : Pauli.Physical S) (hr : W.Recurrent f) : Equiv.Perm (Lists hf hs) := by
  let _ : Finite (Lists hf hs) := Set.finite_range _
  exact Equiv.ofBijective (shift (he := he) hf hs H)
    ⟨Finite.injective_iff_surjective.mpr (shift_surjective (he := he) hf hs H hr),
      shift_surjective (he := he) hf hs H hr⟩

theorem shift_apply_pow (H : Pauli.Physical S) (hr : W.Recurrent f)
    (a : Lists hf hs) (n k : ℕ) :
    ((shiftPerm (he := he) hf hs H hr ^ n) a).val k = a.val (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    change ((shiftPerm (he := he) hf hs H hr ^ n) a).val (k+1) = a.val (k+(n+1))
    rw [ih,show k+1+n = k+(n+1) by omega]

include he in
theorem periodic_lists (H : Pauli.Physical S) (hr : W.Recurrent f) :
    ∃ n : ℕ, 0 < n ∧ ∀ a k, trace hf hs a (k+n) = trace hf hs a k := by
  by_cases h : Nonempty (W.Unregistered f)
  · let _ : Finite (Lists hf hs) := Set.finite_range _
    let _ : Fintype (Lists hf hs) := Fintype.ofFinite _
    let _ : Nonempty (Lists hf hs) := h.elim fun x => ⟨⟨trace hf hs x,x,rfl⟩⟩
    let T := shiftPerm (he := he) hf hs H hr
    let n := Fintype.card (Equiv.Perm (Lists hf hs))
    have hn : 0 < n := Fintype.card_pos
    have heq : T ^ n = 1 := pow_card_eq_one
    refine ⟨n,hn,fun a k => ?_⟩
    let j : Lists hf hs := ⟨trace hf hs a,a,rfl⟩
    have ht := shift_apply_pow (he := he) hf hs H hr j n k
    change ((T ^ n) j).val k = _ at ht
    rw [heq] at ht
    exact ht.symm
  exact ⟨1,Nat.one_pos,fun a => (h ⟨a⟩).elim⟩

theorem trace_nonbacktracking (hfull : W.FullAt f) (a : W.Unregistered f) (n : ℕ) :
    W.oppositeFormal he (trace hf hs a n) ≠ trace hf hs a (n+1) := by
  intro h
  obtain ⟨M,g⟩ := next_step hf hs ((next hf hs)^[n] a)
  have e := congrArg Sigma.fst h
  dsimp only [trace] at e
  rw [Function.iterate_succ_apply'] at e
  exact g.nonbacktracking hfull e.symm

theorem trace_no_reflection (hfull : W.FullAt f) (a : W.Unregistered f) :
    ¬ ∃ c : ℕ, ∀ n ≤ c, trace hf hs a n = W.oppositeFormal he (trace hf hs a (c-n)) :=
  no_reflection (W.oppositeFormal he) (trace hf hs a) (fun _ => oppositeFormal_ne_self _)
    (trace_nonbacktracking hf hs hfull a)

include he in
theorem reversed_prefix (H : Pauli.Physical S) (a : W.Unregistered f) (c : ℕ) :
    ∃ b : W.Unregistered f, ∀ n ≤ c,
      trace hf hs b n = W.oppositeFormal he (trace hf hs a (c-n)) := by
  let z := (next hf hs)^[c] a
  have hpeer : ¬W.hit f (W.peer z.val) := by
    obtain ⟨M,g⟩ := to_peer z.val
    exact mt (g.hit f).mpr z.property
  let b : W.Unregistered f := ⟨W.peer z.val,hpeer⟩
  refine ⟨b,fun n hn => ?_⟩
  let y := (next hf hs)^[c-n] a
  have heq : (next hf hs)^[n] y = z := by
    change (next hf hs)^[n] ((next hf hs)^[c-n] a) = _
    rw [← Function.iterate_add_apply,show n+(c-n)=c by omega]
  have hp := trace_path hf hs y n
  rw [heq] at hp
  obtain ⟨M,hM⟩ := hp
  obtain ⟨T,hT⟩ := hM.reversed_points
  obtain ⟨P,hP⟩ := trace_path hf hs b n
  have eq : 1 < (W.pointSpace b.val).rank := by
    obtain ⟨L,g⟩ := next_step hf hs b
    exact g.start_rank
  exact (hP.same_formal (he := he) H hf eq hT).trans (formal_peer (he := he) y.val)

private theorem no_shifted_reflection {K : Type} (rev : K → K) (s : ℕ → K)
    (h₀ : ∀ n, rev (s n) ≠ s n) (h₁ : ∀ n, rev (s n) ≠ s (n+1))
    {c k : ℕ} (hk : k ≤ c) : ¬ ∀ n ≤ c, s (n+k) = rev (s (c-n)) := by
  intro h
  let p := (c+k) / 2
  have hp : k ≤ p := by unfold p; omega
  rcases Nat.mod_two_eq_zero_or_one (c+k) with e|e
  · have eq := h (p-k) (by unfold p; omega)
    rw [Nat.sub_add_cancel hp,show c-(p-k) = p by unfold p; omega] at eq
    exact h₀ p eq.symm
  · have eq := h (p+1-k) (by unfold p; omega)
    rw [Nat.sub_add_cancel (hp.trans (Nat.le_succ _)),show c-(p+1-k) = p by unfold p; omega] at eq
    exact h₁ p eq.symm

include he in
theorem reversed_cycle_disjoint (H : Pauli.Physical S) (hr : W.Recurrent f)
    (hfull : W.FullAt f) (a : W.Unregistered f) :
    ∃ c : ℕ, 0 < c ∧ ∃ b : W.Unregistered f,
      (∀ n ≤ c, trace hf hs b n = W.oppositeFormal he (trace hf hs a (c-n))) ∧
        ∀ k, trace hf hs b ≠ fun n => trace hf hs a (n+k) := by
  obtain ⟨c,hc,hperiod⟩ := periodic_lists (he := he) hf hs H hr
  obtain ⟨b,hb⟩ := reversed_prefix (he := he) hf hs H a c
  refine ⟨c,hc,b,hb,fun k heq => ?_⟩
  have hrepeat (i q : ℕ) : trace hf hs a (i+c*q) = trace hf hs a i := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,hperiod,ih]
  apply no_shifted_reflection (W.oppositeFormal he) (trace hf hs a)
    (fun n => oppositeFormal_ne_self _)
    (trace_nonbacktracking hf hs hfull a) (Nat.le_of_lt (Nat.mod_lt k hc))
  intro n hn
  have ht := congrFun heq n
  change _ = trace hf hs a (n+k) at ht
  rw [← Nat.mod_add_div k c,← Nat.add_assoc,hrepeat] at ht
  exact ht.symm.trans (hb n hn)

end Unregistered

end Holant.Pauli.Sites.Selection
