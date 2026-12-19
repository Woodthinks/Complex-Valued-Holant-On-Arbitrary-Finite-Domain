import Holant.ClassicalListen

/-!
# A catalog of labelled registers

The same sort can be used any number of times. Its placement and
orthogonal sectors specify the interpretation of one label. A tuple
of labels uses independent copies of these placements.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Display

open Conditional Change Assembly

variable {C D σ I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {L : σ → Type} [∀ u, Fintype (L u)]

structure Catalog (S : Set (Gate G D)) (L : σ → Type) [∀ u, Fintype (L u)] where
  A : σ → Type
  [finite : ∀ u, Fintype (A u)]
  [decide : ∀ u, DecidableEq (A u)]
  [occupied : ∀ u, Nonempty (A u)]
  P : ∀ u, Placement C D (A u)
  E : ∀ u, L u → Op (A u)
  code : ∀ u, Code S (P u) (E u)

attribute [instance] Catalog.finite Catalog.decide Catalog.occupied

namespace Catalog

variable (W : Catalog S L)

attribute [local instance] tupleSort Family.tupleEq

local instance occupiedTuple {A : σ → Type} [∀ t, Nonempty (A t)] (s : I → σ) (i : I) :
    Nonempty ((A ∘ s) i) := inferInstanceAs (Nonempty (A (s i)))

def place [Fintype I] [DecidableEq I] (s : I → σ) : Placement C D (Tuple W.A s) :=
  arena (B := W.A ∘ s) (fun i => W.P (s i))

def sectors [Fintype I] (s : I → σ) : Tuple L s → Op (Tuple W.A s) :=
  family (B := W.A ∘ s) (J := L ∘ s) (fun i => W.E (s i))

def Has (s : I → σ) (f : Tuple L s → ℂ) : Prop :=
  ∀ [Fintype I] [DecidableEq I], (W.place s).Allows S (diag (W.sectors s) f)

variable [DecidableEq D] [Nonempty D] [Fintype I] [Fintype J]

theorem joint (H : Physical S) [DecidableEq I] (s : I → σ) :
    Code S (W.place s) (W.sectors s) :=
  joint_code (B := W.A ∘ s) (J := L ∘ s) H (fun i => W.code (s i))

theorem watch (H : Physical S) [DecidableEq I] (s : I → σ) (i : I) :
    ((W.place s).pair (W.P (s i))).Allows S
      (Register.control (W.sectors s) (fun x => W.E (s i) (x i))) :=
  observe (B := W.A ∘ s) (J := L ∘ s) H (fun j => W.code (s j)) i

set_option maxHeartbeats 750000 in
theorem assign (H : Physical S) {s : I → σ} {f : Tuple L s → ℂ} (hf : W.Has s f)
    {X : Type} [Fintype X] [DecidableEq X] {Q : Placement C D X}
    {F : J → Op X} (k : Code S Q F) (v : J → Tuple L s)
    (hv : ∀ i, (Q.pair (W.P (s i))).Allows S
      (Register.control F (fun j => W.E (s i) (v j i)))) :
    Q.Allows S (diag F (f ∘ v)) := by
  let r := fun (i : I) (j : J) (x : Tuple L s) => v j i = x i
  have edges (i : I) : (Q.pair (W.place s)).Allows S
      (Reader.controlled F (W.sectors s) (fun j x => if r i j x then 1 else 0)) :=
    link H (W.code (s i)) (fun j => v j i) (fun x : Tuple L s => x i)
      (hv i) (W.watch H s i)
  have hr := all H k (W.joint H s) r edges
  have hh := apply_relation H k (W.joint H s) _ f hr hf
  refine Eq.mp (congrArg (Q.Allows S) (congrArg (diag F) ?_)) hh
  funext j
  have he (x : Tuple L s) : (∀ i, r i j x) ↔ v j = x := funext_iff.symm
  simp only [he]
  simp

omit [Fintype J] in
theorem pull (H : Physical S) (s : J → σ) (u : I → J)
    {f : Tuple L (s ∘ u) → ℂ} (hf : W.Has (s ∘ u) f) :
    W.Has s (fun x => f fun i => x (u i)) := by
  intro _ _
  exact W.assign H hf (W.joint H s) (fun x i => x (u i)) (fun i => W.watch H s (u i))

end Catalog

end Display

end Holant.Pauli

