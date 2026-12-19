import Holant.ClassicalRouteDetect
import Holant.ClassicalRouteMoment

/-!
# Terminal constraints inside the classical family

A label test may lose some nonzero values in the residue field.
The physical moment is lifted integrally before taking its support,
so the resulting indicator records actual residue nonvanishing.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Transition Display

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {C D σ I J A X O K : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)] [Fintype I] [DecidableEq I]
  [Fintype J] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
  [CommRing O] [Field K] [Fintype K]
  {s : I → σ} {x : Tuple L s → J}
  {φ : O →+* ℂ} {ρ : O →+* K} {a : Coordinates X ℂ}
  {P : Placement C D A} {U : Placement C D X}
  {E : J → Op A} {M : J → Map X X} {R : J → MapOn X K}

theorem terminal_of_moments (W : Catalog S L) (H : Physical S) (h : Code S P E)
    (hx : Reads S (W.place s) (W.sectors s) P E x)
    (hg : Available S P E U.dual U M)
    (hr : ∀ j m,∃ z : O,φ z = gate m (M j) ∧ ρ z = gate m (R j))
    {B : Type} (u v : J → B) (T : B → Matrix X X K)
    (ht : ∀ i j, i ≠ j → T i * T j = 0)
    (hs : ∀ j, ∃ N p, Step (T (u j)) (T (v j)) N (R j) p) :
    ((W.family H).integral φ).Realizes ρ s
      {y | u (x y) = v (x y) ∧ partialTrace (R (x y)) ≠ 0} := by
  obtain ⟨m,hm,he⟩ := detects R u v T ht hs
  choose f hf hj using fun j => hr j m
  have hu := W.signal H h hx (gate_realized H h hg hm)
  have hy : ((W.family H).integral φ).has s (f ∘ x) := by
    change (W.family H).has s (fun y => φ (f (x y)))
    simpa only [hf] using hu
  have ht' : {y | u (x y) = v (x y) ∧ partialTrace (R (x y)) ≠ 0} =
      {y | ρ ((f ∘ x) y) ≠ 0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hj, he]
  rw [ht']
  exact ((W.family H).integral φ).support ρ hy

theorem terminal (W : Catalog S L) (H : Physical S) (h : Code S P E)
    (hx : Reads S (W.place s) (W.sectors s) P E x)
    (hg : Available S P E U.dual U M) (hr : ∀ j, Rel φ ρ a a (M j) (R j))
    {B : Type} (u v : J → B) (T : B → Matrix X X K)
    (ht : ∀ i j, i ≠ j → T i * T j = 0)
    (hs : ∀ j, ∃ N p, Step (T (u j)) (T (v j)) N (R j) p) :
    ((W.family H).integral φ).Realizes ρ s
      {y | u (x y) = v (x y) ∧ partialTrace (R (x y)) ≠ 0} :=
  terminal_of_moments W H h hx hg (fun j => (hr j).moment_lift) u v T ht hs

end Route

end Holant.Pauli

