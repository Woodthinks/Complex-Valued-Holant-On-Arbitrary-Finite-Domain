import Holant.ClassicalRouteStream

/-! A finite piece of an actual formal stream has a physical schedule
with exactly those visits and with the corresponding embedded path row. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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

def Schedule.size {x y : W.Formal} : Schedule W he x y → ℕ
  | .visit _ _ _ _ => 1
  | .append s t => s.size + t.size

def Schedule.follows {x y : W.Formal} : Schedule W he x y → (ℕ → W.Formal) → ℕ → Prop
  | .visit v i j _, A, k =>
      A k = ⟨⟨v,i.1⟩,i.2⟩ ∧ A (k+1) = W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩
  | .append s t, A, k => s.follows A k ∧ t.follows A (k+s.size)

variable (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

include he H in
theorem CountedTravel.trace_endpoint {n : ℕ} (g : CountedTravel W f x y M n)
    (hx : ¬ W.hit f x) : Unregistered.trace hf hs ⟨x,hx⟩ n = formalAt y := by
  let a : W.Unregistered f := ⟨x,hx⟩
  obtain ⟨L,hL⟩ := Unregistered.next_step hf hs a
  obtain ⟨T,hT⟩ := Unregistered.trace_path hf hs a n
  exact hT.same_formal (he := he) H hf hL.start_rank g

include he in
theorem Leap.one_visit (g : W.Leap f x y M) (A : ℕ → W.Formal) (n : ℕ)
    (hx : A n = formalAt x) (hy : A (n+1) = formalAt y) :
    ∃ s : Schedule W he (formalAt x) (formalAt y),
      s.size = 1 ∧ s.follows A n ∧ (s.rows H hf).relation (sectorAt x) (sectorAt y) (W.liftMap M) := by
  have hM := g.proportional hf
  cases g with
  | pair v a c hr i j hb Q u =>
    have e := u.indices he
    subst y
    have law := transition_wire_pure hf he v a hr hb Q u
    have hT := W.embedded_step (x := W.point v a i)
      (y := ⟨N.σ (W.point v a j).1,(W.wireIndex he (W.point v a j).1).point
        (W.point v a j).2⟩) hM
    exact ⟨.visit v i j hb.2.1.symm,rfl,⟨hx,hy⟩,a,rfl,rfl,law,map_live hT⟩

include he in
theorem CountedTravel.on_trace {n : ℕ} (g : CountedTravel W f x y M n) (hx : ¬ W.hit f x) :
    (n = 0 ∧ x = y ∧ HEq M (1 : Op (SpaceAt x))) ∨
    ∃ s : Schedule W he (formalAt x) (formalAt y),
      s.size = n ∧ s.follows (Unregistered.trace hf hs ⟨x,hx⟩) 0 ∧
        (s.rows H hf).relation (sectorAt x) (sectorAt y) (W.liftMap M) := by
  induction g with
  | start => exact .inl ⟨rfl,rfl,HEq.rfl⟩
  | next s t ih =>
    have hu := s.trace_endpoint (he := he) H hf hs hx
    have hv := (s.next t).trace_endpoint (he := he) H hf hs hx
    obtain ⟨q,hq,hq',hr⟩ := t.one_visit (he := he) H hf _ _ hu hv
    apply Or.inr
    rcases ih with ⟨rfl,rfl,heq⟩|⟨p,hp,hp',ht⟩
    · rw [eq_of_heq heq,Matrix.one_mul]
      exact ⟨q,hq,hq',hr⟩
    refine ⟨p.append q,by rw [Schedule.size,hp,hq],⟨hp',?_⟩,?_⟩
    · simpa only [hp,Nat.zero_add] using hq'
    apply ((p.rows H hf).append_relation (q.rows H hf) H (W.edgeSectors_sectors _)).mpr
    refine ⟨_,_,_,ht,hr,?_⟩
    have hP := W.embedded_comp (x := _) (y := _) (z := _) (counted_proportional s) (t.proportional hf)
    rw [liftMap,liftMap,liftMap,C_mul_C,← Matrix.conjTranspose_mul,hP]
where
  counted_proportional {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ} {n : ℕ}
      (g : CountedTravel W f x y M n) : Slot.Toral.Proportional M := by
    induction g with
    | start => exact Slot.Toral.Proportional.id
    | next _ g ih => exact ih.mul (g.proportional hf)

include he H in
theorem Unregistered.cycle_display (hr : W.Recurrent f) :
    ∃ l : ℕ, 0 < l ∧ ∀ a : W.Unregistered f,
      ∃ s : Schedule W he (formalAt a.val) (formalAt a.val),
        s.size = l ∧ s.follows (trace hf hs a) 0 := by
  obtain ⟨l,hl,hperiod⟩ := periodic_lists (he := he) hf hs H hr
  refine ⟨l,hl,fun a => ?_⟩
  obtain ⟨M,hM⟩ := trace_path hf hs a l
  rcases hM.on_trace (he := he) H hf hs a.property with ⟨h,_⟩|⟨s,hs',ht,_⟩
  · omega
  have h : formalAt ((next hf hs)^[l] a).val = formalAt a.val := by
    have e := hperiod a 0
    simpa only [Nat.zero_add,trace,Function.iterate_zero,id_eq] using e
  exact castCycle h ⟨s,hs',ht⟩
where
  castCycle {a : W.Unregistered f} {y : W.Formal} {l : ℕ} (e : y = formalAt a.val)
      (h : ∃ s : Schedule W he (formalAt a.val) y, s.size = l ∧ s.follows (trace hf hs a) 0) :
      ∃ s : Schedule W he (formalAt a.val) (formalAt a.val), s.size = l ∧ s.follows (trace hf hs a) 0 :=
    e ▸ h

end Holant.Pauli.Sites.Selection
