import Holant.ClassicalRoutePrefix
import Holant.ClassicalRouteChoiceScale

/-! The references selected by the periodic display are either normalized
trace maps or conjugations by the coefficient of an actual pure path. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open Slot.Toral Slot.Hilbert
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}

abbrev pointAt (x : W.Formal) (a : (W.item x.1).J) : W.Point := ⟨x.1,a,x.2⟩

def ActualRow (W : N.Selection) (f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ)
    (x y : W.Point) (A : Map (D × D) (D × D)) : Prop :=
  (∃ M, W.Travel f x y M ∧ A = W.liftMap M) ∨
    A = Z (W.pointSpace x) (W.pointSpace y)

variable {x y z : W.Point} {A B : Map (D × D) (D × D)}

omit [DecidableEq D] in
theorem point_support (x : W.Point) : Support (W.pointSpace x) :=
  legal ((W.item x.1).L.position_iso x.2.2 x.2.1)

omit [DecidableEq D] in
theorem ActualRow.comp (hf : W.Flat f)
    (h : W.ActualRow f x y A) (k : W.ActualRow f y z B) : W.ActualRow f x z (A*B) := by
  rcases h with ⟨M,hM,rfl⟩|rfl <;> rcases k with ⟨T,hT,rfl⟩|rfl
  · refine .inl ⟨M*T,hM.append hT,?_⟩
    rw [liftMap,liftMap,liftMap,C_mul_C,← Matrix.conjTranspose_mul,
      W.embedded_comp (hM.proportional hf) (hT.proportional hf)]
  · exact .inr (C_mul_Z _ _ _ _ _ (W.embedded_pure (hM.proportional hf)) (point_support x))
  · exact .inr (Z_mul_C _ _ _ _ _ (W.embedded_pure (hT.proportional hf)) (point_support z))
  · exact .inr (Z_mul_Z _ _ _ (point_support y))

variable (H : Pauli.Physical S) (hf : W.Flat f)

include he in
theorem visitRows_actual (v : V) (i j : W.Positions v) (hn : i ≠ j)
    (a : W.LabelsAt v) (hl : W.ketAt f v a ≠ 0) :
    let T := W.visitRows H hf he v i j hn
    W.ActualRow f (W.point v a i)
      (pointAt (W.oppositeFormal he ⟨⟨v,j.1⟩,j.2⟩) (T.b a)) (T.maps a) := by
  obtain ⟨c,_,hc⟩ := hf.ready v
  let hr := hc a hl
  by_cases b : hr.Bond i j
  · obtain ⟨Q⟩ := b.extract
    obtain ⟨y,L,h⟩ := wire_exists (W.point v a j)
    have e := h.indices he
    subst y
    exact .inl ⟨_,(Leap.pair v a (c a) hr i j b Q h).travel,transition_wire_pure hf he v a hr b Q h⟩
  obtain ⟨M,hM⟩ := visitRows_step H hf he v i j hn a hr
  exact .inr (hM.product b)

theorem Schedule.actual {x y : W.Formal} (s : Schedule W he x y)
    {a : (W.item x.1).J} {b : (W.item y.1).J} (r : (s.rows H hf).relation a b A) :
    W.ActualRow f (pointAt x a) (pointAt y b) A := by
  induction s generalizing A with
  | visit v i j hn =>
    change (W.visitRows H hf he v i j hn).relation a b A at r
    rcases r with ⟨t,rfl,rfl,rfl,ht⟩
    exact visitRows_actual (he := he) H hf v i j hn t
      (fun e => ht (W.transition_inactive i j t hn e))
  | append s t ih ih' =>
    obtain ⟨d,B,E,hB,hE,rfl⟩ := ((s.rows H hf).append_relation (t.rows H hf) H
      (W.edgeSectors_sectors _)).mp r
    exact (ih hB).comp hf (ih' hE)

theorem Schedule.walk_actual {x : W.Formal} (s : Schedule W he x x)
    {a b : (W.item x.1).J} {n : ℕ} (hn : 0 < n)
    (r : walk (s.rows H hf).relation n a b A) : W.ActualRow f (pointAt x a) (pointAt x b) A := by
  induction n generalizing a b A with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · rw [e,walk_one] at r
      exact s.actual H hf r
    obtain ⟨c,B,E,hB,hE,rfl⟩ := r
    exact (ih (Nat.pos_of_ne_zero e) hB).comp hf (s.actual H hf hE)

theorem Schedule.reference_at {x : W.Formal} (s : Schedule W he x x) {scale : ℕ}
    (w : Periodic S (W.edgePlacement x) (W.edgeSectors x) (s.rows H hf).relation scale)
    (j : (W.item x.1).J) :
    (∃ M : Op (SpaceAt (pointAt x j)), W.Travel f (pointAt x j) (pointAt x j) M ∧
      w.reference j = W.liftMap M ∧ ∃ c : ℂ, c ≠ 0 ∧
        (w.block j).inverse = c • (W.embedded M)ᴴ) ∨
      (w.reference j = Z (W.edgeSectors x j) (W.edgeSectors x j) ∧
        ∃ c : ℂ, c ≠ 0 ∧ (w.block j).inverse = c • W.edgeSectors x j) := by
  have h := s.walk_actual H hf (Route.length_pos (Fintype.card (D × D))) (w.closed j)
  rcases h with ⟨M,hM,hA⟩|hA
  · refine .inl ⟨M,hM,hA,?_⟩
    have hp : Pure (W.edgeSectors x j) (W.edgeSectors x j) (W.embedded M) (W.embedded M)ᴴ :=
      W.embedded_pure (x := pointAt x j) (y := pointAt x j) (hM.proportional hf)
    exact (w.block j).inverse_smul_of_pure hp hA
  exact .inr ⟨hA,(w.block j).inverse_smul_of_product hA⟩

end Holant.Pauli.Sites.Selection
