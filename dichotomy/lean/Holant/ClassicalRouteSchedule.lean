import Holant.ClassicalRouteWidth
import Holant.MachineTransitionWidth

/-!
# A uniform bound for every schedule prefix

The schedule lists local maps and their endpoint names. A joint
physical realization is required only for two choices of a single
visit at a time. This generates all pairwise comparisons of full
prefixes by induction on their lengths.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {α D L : Type} [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {d b : ℕ} {A : Schedule L b d ℂ}

def ProductOf (P Q : Op (Fin d)) (T : Map (Fin d) (Fin d)) : Prop :=
  ∃ (M : Op (Fin d)) (p : Prop), Step P Q M T p

structure Lists (S : Set (Gate G D)) (A : Schedule L b d ℂ) where
  site : Fin (A.steps+1) → Placement α D (Fin d)
  E : Fin (A.steps+1) → Fin b → Op (Fin d)
  initial : ∀ u ∈ A.initial, ProductOf (E 0 u.1) (E 0 u.2.1) u.2.2
  entry : ∀ i u, u ∈ A.options i →
    ProductOf (E i.castSucc u.1) (E i.succ u.2.1) u.2.2
  pairInitial : ∀ u ∈ A.initial, ∀ v ∈ A.initial,
    Both S (site 0) (site 0) u.2.2 v.2.2
  pairEntry : ∀ i u, u ∈ A.options i → ∀ v, v ∈ A.options i →
    Both S (site i.castSucc) (site i.succ) u.2.2 v.2.2

namespace Lists

variable (L' : Lists S A)

omit [DecidableEq D] [Nonempty D] in
theorem product {i : Fin (A.steps+1)} {u : Key b d ℂ} (h : A.Reaches i u) :
    ProductOf (L'.E 0 u.1) (L'.E i u.2.1) u.2.2 := by
  induction h with
  | start g => exact L'.initial _ g
  | @next j u v _ g e ih =>
    obtain ⟨M,p,h⟩ := ih
    obtain ⟨N,q,k⟩ := L'.entry j v g
    rw [e] at h
    exact ⟨M*N,p ∧ q,h.comp k⟩

theorem previous {i : Fin A.steps} {z : Key b d ℂ} (h : A.Reaches i.succ z) :
    ∃ u v, A.Reaches i.castSucc u ∧ v ∈ A.options i ∧ z = multiply u v := by
  have he : A.run.names i.succ =
      ((A.run.names i.castSucc).flatMap (fun u => (A.options i).filterMap (attach u))).dedup :=
    A.run.names_next i
  rw [A.reaches_iff,he,List.mem_dedup,List.mem_flatMap] at h
  obtain ⟨u,hu,hv⟩ := h
  obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hv
  refine ⟨u,v,(A.reaches_iff _ _).mpr hu,hv,?_⟩
  unfold attach at e
  split at e
  · exact (Option.some.inj e).symm
  contradiction

theorem pair (H : Physical S) (i : Fin (A.steps+1)) {u v : Key b d ℂ}
    (h : A.Reaches i u) (g : A.Reaches i v) :
    Both S (L'.site 0) (L'.site i) u.2.2 v.2.2 := by
  induction i using Fin.induction generalizing u v with
  | zero =>
    cases h with
    | start hu =>
      cases g with
      | start hv => exact L'.pairInitial _ hu _ hv
  | succ j ih =>
    obtain ⟨u₀,u₁,hu,h',rfl⟩ := previous (i := j) h
    obtain ⟨v₀,v₁,hv,g',rfl⟩ := previous (i := j) g
    exact Both.append H (ih hu hv) (L'.pairEntry _ _ h' _ g')

include L'

theorem fixed (H : Physical S) (i : Fin (A.steps+1)) (a : Fin b × Fin b) :
    Fintype.card (A.At i a) ≤ d ^ 4 := by
  conv_rhs => rw [← Fintype.card_fin d]
  refine width H (U := L'.site 0) (V := L'.site i) ?_ (A.injective i a) ?_ ?_
  · exact fun j k _ => L'.pair H i (A.reaches i j.val) (A.reaches i k.val)
  · intro j
    obtain ⟨_,_,h⟩ := L'.product (A.reaches i j.val)
    exact map_live h
  intro j
  obtain ⟨_,_,h⟩ := L'.product (A.reaches i j.val)
  exact normalized_step h

theorem bound (H : Physical S) (i : Fin (A.steps+1)) :
    (A.run.names i).length ≤ b*b*d^4 :=
  A.width i (L'.fixed H i)

end Lists

end Route

end Holant.Pauli

