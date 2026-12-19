import Holant.ClassicalRouteVisits

/-!
# Determinacy along all finite histories

A disagreement after two aligned histories pulls back to their
common initial block. At every previous visit both transfer matrices
are pure. Prefixing a disagreement by a pair of pure transfers
preserves the pure versus product distinction. The Gram comparison
rules this out at a block of dimension greater than one.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Tour
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {n b : ℕ}

namespace Visits

variable (L : Visits S X n b) (H : Physical S)

def Disagreement (x y : Station n b) : Prop :=
  ∃ (z : End n) (Q R M N : Op X) (A B : Map X X),
    Both S (L.V x.1) (L.V z) A B ∧
    Step (L.block x) Q M A True ∧ Step (L.block y) R N B False

include H

theorem previous {x y u v : Station n b} (e : x.1 = y.1) (f : u.1 = v.1)
    (p : L.rule x u) (q : L.rule y v) (d : L.Disagreement u v) : L.Disagreement x y := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨c,hc⟩ := q
  obtain ⟨z,Q,R,M,N,A,B,j,s,t⟩ := d
  have h := L.common x y e a c u.1
  have k := L.selected y c hc
  rw [← f] at k
  exact ⟨z,Q,R,_,_,_,_,Both.append H h j,by simpa using (L.selected x a ha).comp s,
    by simpa using k.comp t⟩

theorem aligned {s x y : Station n b} {k : ℕ}
    (hd : 1 < (L.block s).rank) (h : Guide.Aligned L.rule s k x y) :
    ¬ L.Disagreement x y := by
  induction h with
  | here =>
    rintro ⟨_,_,_,_,_,_,_,j,s,t⟩
    exact Both.contradiction H j s t hd
  | step g p q e ih => exact fun h => ih (L.previous H g.same e p q h)

theorem coupled {s x y : Station n b} {k : ℕ}
    (hd : 1 < (L.block s).rank) (h : Guide.Aligned L.rule s k x y)
    (a : L.choose x) (c : L.choose y) {u : Station n b} (ha : L.go x a = some u) :
    (L.go y c).map Prod.fst = some u.1 := by
  by_contra hn
  have t := L.step y c u.1
  rw [propext (iff_false_intro hn)] at t
  exact L.aligned H hd h ⟨u.1,_,_,_,_,_,_,L.common x y h.same a c u.1,
    L.selected x a ha,t⟩

variable {active : Station n b → Prop}

theorem compare (dim : ∀ s, active s → 1 < (L.block s).rank)
    (seen : ∀ s, active s → Nonempty (L.choose s))
    (closed : ∀ s t, active s → L.rule s t → active t) :
    Guide.Compare L.rule active := by
  intro s hs k x y h u p
  obtain ⟨a,ha⟩ := p
  have ht : active y := by
    have g := h.right
    clear h ha a
    induction g with
    | here => exact hs
    | step _ ht ih => exact closed _ _ ih ht
  have he := fun c => L.coupled H (dim s hs) h a c ha
  refine ⟨?_,?_⟩
  · obtain ⟨c⟩ := seen y ht
    cases hc : L.go y c with
    | none => have hw := he c; simp [hc] at hw
    | some w => exact ⟨w,c,hc⟩
  rintro w ⟨c,hc⟩
  simpa [hc] using he c

theorem predictable (dim : ∀ s, active s → 1 < (L.block s).rank)
    (seen : ∀ s, active s → Nonempty (L.choose s))
    (closed : ∀ s t, active s → L.rule s t → active t) :
    Guide.Predictable L.rule active :=
  (L.compare H dim seen closed).predictable

end Visits

end Route

end Holant.Pauli

