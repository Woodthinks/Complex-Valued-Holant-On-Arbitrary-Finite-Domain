import Holant.ClassicalRouteRigid

/-!
# Reusing a reachable key on the next visit

An encoded key has both a copiable line and a controlled copy of
the map itself. The latter is essential for extending the path
without retaining a representative history. Products of the old
key and a local transfer generate the next group of keys.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A X I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype A] [Fintype X]
  [DecidableEq A] [DecidableEq X]
  {E : I → Op A} {M : I → Map X X} {L : J → Map X X}
  {α D : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)}
  {P : Placement α D A} {U V W : Placement α D X}

def records (U V : Placement α D X) :=
  (V.dual.pair U).pair (V.dual.pair U).dual

def record (L : J → Map X X) (j : J) := line (vector (L j))

structure Named (S : Set (Gate G D)) (U V : Placement α D X)
    (L : J → Map X X) : Prop where
  code : Code S (records U V) (record L)
  acts : Available S (records U V) (record L) V.dual U L

def Covers (M : I → Map X X) (L : J → Map X X) : Prop :=
  Function.Injective L ∧ (∀ j, L j ≠ 0) ∧ (∀ j, ∃ i, M i = L j) ∧
    ∀ i, M i ≠ 0 → ∃ j, L j = M i

omit [Fintype I] [DecidableEq I] [Fintype J] [Fintype X] [DecidableEq X] in
theorem Covers.encodes (h : Covers M L) : Encodes (vector ∘ M) (vector ∘ L) := by
  refine ⟨vector_injective.comp h.1,?_⟩
  rintro w
  constructor
  · rintro ⟨⟨i,rfl⟩,hn⟩
    obtain ⟨j,hj⟩ := h.2.2.2 i (mt (vector_zero _).mpr hn)
    exact ⟨j,congrArg vector hj⟩
  rintro ⟨j,rfl⟩
  obtain ⟨i,hi⟩ := h.2.2.1 j
  exact ⟨⟨i,congrArg vector hi⟩,mt (vector_zero _).mp (h.2.1 j)⟩

def indicator (r : I → J → Prop) (i : I) (j : J) : ℂ :=
  if r i j then 1 else 0

def initial (M : I → Map X X) (L : J → Map X X) : I → J → ℂ :=
  indicator (fun i j => M i = L j)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq X] in
theorem initial_eq (M : I → Map X X) (L : J → Map X X) :
    initial M L = (fun i j => if vector (M i) = vector (L j) then 1 else 0) := by
  funext i j
  by_cases he : M i = L j
  · rw [initial,indicator,ite_eq_left he,ite_eq_left (congrArg vector he)]
  rw [initial,indicator,ite_eq_right he,ite_eq_right (vector_injective.ne he)]

theorem graph (H : Physical S) (h : Code S P E) (hg : Available S P E V.dual U M)
    (hn : ∀ i, Normalized (M i)) (hc : Covers M L) :
    Code S (records U V) (record L) ∧
      (P.pair (records U V)).Allows S (Reader.controlled E (record L) (initial M L)) := by
  have hv : (P.pair (records U V)).Allows S
      (Register.control E (fun i => vecMulVec (vector (M i)) (star (vector (M i))))) :=
    vectorize (Q := V.dual.pair U) (T := fun i => fold (M i)) H h hg
  rw [initial_eq]
  exact (bounded (Q := records U V) (v := fun i => vector (M i)) (u := fun j => vector (L j))
    H h (rigid_transfer hn) hc.encodes hv).2

theorem name (H : Physical S) (h : Code S P E) (hg : Available S P E V.dual U M)
    (hn : ∀ i, Normalized (M i)) (hc : Covers M L) :
    Named S U V L ∧
      (P.pair (records U V)).Allows S (Reader.controlled E (record L) (initial M L)) := by
  obtain ⟨hk,ht⟩ := graph H h hg hn hc
  refine ⟨⟨hk,?_⟩,ht⟩
  exact transfer (Q := records U V) (R := V.dual.pair U) (F := record L)
    (r := fun i j => M i = L j) (U := fun i => fold (M i)) (V := fun j => fold (L j))
    H h hk hc.2.2.1 ht hg (fun _ _ e => congrArg fold e)

variable {K : Type} [Fintype K] {N : K → Map X X}

theorem Named.next (H : Physical S) (h : Code S P E) (hg : Available S P E W.dual V M)
    (k : Named S U V L) [DecidableEq J]
    (hn : ∀ i j, Normalized (L j * M i))
    (hc : Covers (fun p : I × J => L p.2 * M p.1) N) :
    Named S U W N ∧
      ((P.pair (records U V)).pair (records U W)).Allows S
        (Reader.controlled (Display.prod E (record L)) (record N)
          (initial (fun p => L p.2 * M p.1) N)) :=
  name H (h.pair k.code) (compose H h k.code hg k.acts) (fun p => hn p.1 p.2) hc

end Route

end Holant.Pauli

