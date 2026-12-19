import Holant.ClassicalRouteLoopCoefficients

/-! Pure rows read the full word on their starting stream. A cut return
away from its stream layer therefore has the normalized product shape
whenever the starting position is unregistered. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

omit [DecidableEq D] in
theorem CountedTravel.append_counted {n m : ℕ} {T : Matrix (SpaceAt y) (SpaceAt z) ℂ}
    (g : CountedTravel W f x y M n) (h : CountedTravel W f y z T m) :
    CountedTravel W f x z (M*T) (n+m) := by
  induction h with
  | start => simpa only [Matrix.mul_one,Nat.add_zero] using g
  | next _ h ih => simpa only [Matrix.mul_assoc,Nat.add_succ] using ih.next h

omit [DecidableEq D] in
theorem Schedule.follows_shift {x y : W.Formal} (s : Schedule W he x y) (clock : ℕ → W.Formal)
    (n k : ℕ) : s.follows (fun i => clock (i+n)) k ↔ s.follows clock (k+n) := by
  induction s generalizing k with
  | visit => simp only [Schedule.follows,Nat.add_right_comm k 1 n]
  | append p q ih ih' => rw [Schedule.follows,Schedule.follows,ih,ih',Nat.add_right_comm k p.size n]

variable (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

include he in
theorem visitRows_trace_actual (v : V) (i j : W.Positions v) (hn : i ≠ j)
    (a : W.LabelsAt v) (hl : W.ketAt f v a ≠ 0) (hu : ¬ W.hit f (W.point v a i)) :
    let T := W.visitRows H hf he v i j hn
    let x := W.point v a i
    let y := pointAt (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) (T.b a)
    (∃ M, CountedTravel W f x y M 1 ∧ T.maps a = W.liftMap M ∧
      (Schedule.visit (W := W) (he := he) v i j hn).follows (Unregistered.trace hf hs ⟨x,hu⟩) 0) ∨
      T.maps a = Z (W.pointSpace x) (W.pointSpace y) := by
  obtain ⟨c,_,hc⟩ := hf.ready v
  let hr := hc a hl
  by_cases b : hr.Bond i j
  · obtain ⟨Q⟩ := b.extract
    obtain ⟨y,L,h⟩ := wire_exists (W.point v a j)
    have e := h.indices he
    subst y
    let B : Matrix (SpaceAt (W.point v a i)) (SpaceAt (W.point v a j)) ℂ := Q.W
    have g₀ := (CountedTravel.start (W := W) (f := f) (W.point v a i)).next
      (Leap.pair v a (c a) hr i j b Q h)
    have g : CountedTravel W f (W.point v a i) _ (B*L) 1 := by
      simpa only [Matrix.one_mul] using g₀
    exact .inl ⟨_,g,transition_wire_pure hf he v a hr b Q h,rfl,g.trace_endpoint (he := he) H hf hs hu⟩
  obtain ⟨M,hM⟩ := visitRows_step H hf he v i j hn a hr
  exact .inr (hM.product b)

theorem Schedule.trace_actual {x y : W.Formal} (s : Schedule W he x y)
    {a : Labels x} {b : Labels y} {A : Transfer (D := D)}
    (h : (s.rows H hf).relation a b A) (hu : ¬ W.hit f (pointAt x a)) :
    (∃ M, CountedTravel W f (pointAt x a) (pointAt y b) M s.size ∧ A = W.liftMap M ∧
      s.follows (Unregistered.trace hf hs ⟨pointAt x a,hu⟩) 0) ∨ A = Z (W.edgeSectors x a) (W.edgeSectors y b) := by
  induction s generalizing A with
  | visit v i j hn =>
    change (W.visitRows H hf he v i j hn).relation a b A at h
    rcases h with ⟨t,rfl,rfl,rfl,ht⟩
    exact visitRows_trace_actual (he := he) H hf hs v i j hn t
      (fun e => ht (W.transition_inactive i j t hn e)) hu
  | @append x y z s t ih ih' =>
    obtain ⟨j,B,E,hB,hE,rfl⟩ := ((s.rows H hf).append_relation (t.rows H hf) H (W.edgeSectors_sectors _)).mp h
    rcases ih hB hu with ⟨M,hM,rfl,hfollows⟩|rfl
    · have hu' := mt hM.hit.mpr hu
      rcases ih' hE hu' with ⟨T,hT,rfl,hfollows'⟩|rfl
      · refine .inl ⟨M*T,hM.append_counted hT,?_,hfollows,?_⟩
        · rw [liftMap,liftMap,liftMap,C_mul_C,← Matrix.conjTranspose_mul,
            W.embedded_comp (hM.flat_proportional hf) (hT.flat_proportional hf)]
        rw [hM.trace_shift (he := he) H hf hs hu hu'] at hfollows'
        simpa only [Nat.zero_add] using (t.follows_shift _ s.size 0).mp hfollows'
      have heM : Pure (W.edgeSectors x a) (W.edgeSectors y j) (W.embedded M) (W.embedded M)ᴴ :=
        W.embedded_pure (x := pointAt x a) (y := pointAt y j) (hM.flat_proportional hf)
      exact .inr (C_mul_Z _ _ _ _ _ heM (point_support (pointAt x a)))
    rcases t.actual H hf hE with ⟨M,hM,rfl⟩|rfl
    · have heM : Pure (W.edgeSectors y j) (W.edgeSectors z b) (W.embedded M) (W.embedded M)ᴴ :=
        W.embedded_pure (x := pointAt y j) (y := pointAt z b) (hM.proportional hf)
      exact .inr (Z_mul_C _ _ _ _ _ heM (point_support (pointAt z b)))
    exact .inr (Z_mul_Z _ _ _ (point_support (pointAt _ j)))

def Schedule.repeated {x : W.Formal} (s : Schedule W he x x) : ℕ → Schedule W he x x
  | 0 => s
  | n+1 => (s.repeated n).append s

omit [DecidableEq D] in
theorem Schedule.repeated_size {x : W.Formal} (s : Schedule W he x x) (n : ℕ) :
    (s.repeated n).size = s.size * (n+1) := by
  induction n with
  | zero => simp only [Schedule.repeated,Nat.zero_add,Nat.mul_one]
  | succ n ih => rw [Schedule.repeated,Schedule.size,ih]; exact (Nat.mul_succ s.size (n+1)).symm

theorem Schedule.repeated_rows {x : W.Formal} (s : Schedule W he x x) (n : ℕ) :
    ((s.repeated n).rows H hf).relation = walk (s.rows H hf).relation (n+1) := by
  induction n with
  | zero => rw [Schedule.repeated,walk_one]
  | succ n ih =>
    funext a b A
    apply propext
    change ((s.repeated n).rows H hf |>.append (s.rows H hf) H (W.edgeSectors_sectors x)).relation a b A ↔ _
    rw [OpenRows.append_relation,ih]
    rfl

omit [DecidableEq D] in
theorem Schedule.follows_agree {x y : W.Formal} (s : Schedule W he x y)
    {clock word : ℕ → W.Formal} {k i : ℕ} (h : s.follows clock k) (g : s.follows word k)
    (hi : i ≤ s.size) : clock (k+i) = word (k+i) := by
  induction s generalizing k i with
  | visit =>
    change i ≤ 1 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact h.1.trans g.1.symm
    exact h.2.trans g.2.symm
  | append s t ih ih' =>
    by_cases hs : i ≤ s.size
    · exact ih h.1 g.1 hs
    change i ≤ s.size+t.size at hi
    have hg := ih' h.2 g.2 (i := i-s.size) (by omega)
    rwa [Nat.add_assoc,Nat.add_sub_of_le (by omega : s.size ≤ i)] at hg

omit [DecidableEq D] in
theorem Schedule.repeated_follows {x : W.Formal} (s : Schedule W he x x) {clock : ℕ → W.Formal}
    (h : s.follows clock 0) (p : ∀ k, clock (k+s.size) = clock k) (n : ℕ) :
    (s.repeated n).follows clock 0 := by
  have hp (q k : ℕ) : clock (k+s.size*q) = clock k := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,← Nat.add_assoc,p,ih]
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih,?_⟩
    have e : (fun i => clock (i + (s.repeated n).size)) = clock := by
      funext i
      rw [s.repeated_size,hp]
    have g := (s.follows_shift clock (s.repeated n).size 0).mp (e.symm ▸ h)
    exact g

private theorem same_of_periodic_prefix {X : Type} {s t : ℕ → X} {q : ℕ} (hq : 0 < q)
    (hs : ∀ k, s (k+q) = s k) (ht : ∀ k, t (k+q) = t k) (h : ∀ n ≤ q, s n = t n) : s = t := by
  have rep {s : ℕ → X} (h : ∀ k, s (k+q) = s k) (n m : ℕ) : s (n+q*m) = s n := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  funext n
  rw [← Nat.mod_add_div n q,rep hs,rep ht]
  exact h _ (Nat.le_of_lt (Nat.mod_lt _ hq))

theorem Schedule.product_off_stream {x : W.Formal} (s : Schedule W he x x) {scale : ℕ}
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale)
    {clock : ℕ → W.Formal} (hword : s.follows clock 0) (hp : ∀ k, clock (k+s.size) = clock k)
    (j : Labels x) (hu : ¬ W.hit f (pointAt x j))
    (hd : Unregistered.trace hf hs ⟨pointAt x j,hu⟩ ≠ clock) :
    w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) := by
  have hperiod (m k : ℕ) : clock (k + s.size*m) = clock k := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]
  have hq := Route.length_pos (Fintype.card (D × D))
  obtain ⟨q,e⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hw := w.closed j
  rw [e,← s.repeated_rows H hf] at hw
  rcases (s.repeated q).trace_actual H hf hs hw hu with ⟨M,g,hM,hfollows⟩|h
  · exfalso
    apply hd
    apply same_of_periodic_prefix (Nat.mul_pos s.size_pos (Nat.succ_pos q))
    · intro k
      rw [← s.repeated_size]
      exact (congrFun (g.trace_shift (he := he) H hf hs hu hu) k).symm
    · exact hperiod (q+1)
    intro n hn
    have hn' : n ≤ (s.repeated q).size := by rwa [s.repeated_size]
    simpa only [Nat.zero_add] using
      (s.repeated q).follows_agree hfollows (s.repeated_follows hword hp q) hn'
  exact h

theorem Schedule.pure_reference_at_cut {a : W.Unregistered f} (hr : W.Recurrent f)
    (s : Schedule W he (formalAt a.val) (formalAt a.val))
    (hsize : s.size = Unregistered.primitive (he := he) H hf hs hr a)
    (hword : s.follows (Unregistered.trace hf hs a) 0) {scale : ℕ}
    (w : Periodic S (W.edgePlacement (formalAt a.val)) (W.edgeSectors (formalAt a.val))
      (s.rows H hf).relation scale) :
    PureLoop (W.pointSpace a.val) (w.reference (sectorAt a.val)) := by
  obtain ⟨u,G,g⟩ := Unregistered.successor hf hs a
  obtain ⟨T,t⟩ := hr _ _ a.property _ g
  obtain ⟨n,hT⟩ := t.counted
  obtain ⟨m,hm,_,hm'⟩ := (hT.prepend g).at_cut H hf hs hr (Nat.succ_pos n) s hsize hword
  let rows := (s.rows H hf).close
  have hf' := s.rows_total H hf hs
  let E := W.edgeSectors_sectors (formalAt a.val)
  let L := rows.cut H E hf'.1 hf'.2
  have hp : L.Reference m (sectorAt a.val) (W.liftMap (G*T)) :=
    ⟨g.start_rank,hm',_,W.embedded_step (x := a.val) (y := a.val) ((g.proportional hf).mul (t.proportional hf))⟩
  exact (rows.reference H E hf'.1 hf'.2 w _ hm hp).2.2

end Holant.Pauli.Sites.Selection
