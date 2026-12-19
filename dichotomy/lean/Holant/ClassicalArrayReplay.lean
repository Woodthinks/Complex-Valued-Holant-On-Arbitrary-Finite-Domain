import Holant.ClassicalSpreadReplay

/-!
# Replay of arbitrary cut tables from the vertex ket and the existing registers
-/

set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay.System

open Change Conditional Assembly Slot Slot.Array

variable {C D X : Type} [Fintype X] [DecidableEq X] {P : Placement C D X}
  (T : Replay.System C D)

theorem spread {F G : Op (X × X)} {E R : Op X}
    (hf : T.Has (P.pair P) F) (hg : T.Has (P.pair P) G)
    (he : T.Has P E) (hr : T.Has P R) :
    T.Has (P.pair P) (Slot.Spread.state F G E R) := by
  have h := T.mul (T.mul hg (T.pair hr he)) hg
  have hv := T.move (assoc P P P) (T.pair he h)
  have hj := T.pair hf (T.one P)
  exact T.left (T.move (Slot.Spread.move_across P P P) (T.mul (T.mul hj hv) hj))

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)] {E : ∀ t, J t → Op (B t)} {L : ∀ t, Grid (E t)}
  {f : Config B → ℂ} {R : ∀ t, Placement C D (B t)}

theorem grid_gate (h : ∀ t s, T.Has ((R t).pair (R t)) ((L t).gate s))
    (s : Finset (Positions L)) :
    T.Has ((arena R).pair (arena R)) ((grid L).gate s) := by
  rw [operator]
  exact T.move (arena_pair R R) (T.product (P := fun t => (R t).pair (R t))
    (fun t => (L t).gate (subset L s t)) (fun t => h t _))

omit [∀ t, Fintype (J t)] in
theorem branch (h : ∀ t, Sectors (E t)) (he : ∀ t j, T.Has (R t) (E t j))
    (hf : T.Has (arena R) (vecMulVec f (star f))) (a : Config J) :
    T.Has (arena R) (vecMulVec (project E f a) (star (project E f a))) :=
  T.projection (family E a) ((family_sectors h).adj a)
    (T.product (fun t => E t (a t)) (fun t => he t _)) hf

theorem entry (h : ∀ t, Sectors (E t)) (he : ∀ t j, T.Has (R t) (E t j))
    (hg : ∀ t s, T.Has ((R t).pair (R t)) ((L t).gate s))
    (hf : T.Has (arena R) (vecMulVec f (star f)))
    (t : H) (i : (L t).I) (s : Finset (Positions L)) (a : Config J) :
    T.Has ((R t).pair (arena R)) (table L f t i s a) := by
  have hg1 := T.grid_gate (R := R) (L := L) hg {⟨t,i⟩}
  have hg2 := T.grid_gate (R := R) (L := L) hg s
  have he' : T.Has (arena R) (family E a) :=
    T.product (P := R) (fun u => E u (a u)) (fun u => he u _)
  have hb := T.branch (R := R) (f := f) (E := E) h he hf a
  have hu : T.Has ((arena R).pair (arena R)) (joint L f t i s a) :=
    T.spread (P := arena R) hg1 hg2 he' hb
  have hx := T.move (Slot.Spread.align t R (arena R)) hu
  exact T.left hx

theorem retained (h : ∀ t, Sectors (E t)) (he : ∀ t j, T.Has (R t) (E t j))
    (hg : ∀ t s, T.Has ((R t).pair (R t)) ((L t).gate s))
    (hf : T.Has (arena R) (vecMulVec f (star f)))
    (t : H) (i : (L t).I) (s : Finset (Positions L)) :
    T.Has ((R t).pair ((arena R).pair (arena R))) (Center.retain (family E) (table L f t i s)) := by
  have he' (a : Config J) : T.Has (arena R) (family E a) :=
    T.product (P := R) (fun u => E u (a u)) (fun u => he u _)
  have hn (a : Config J) := T.entry (R := R) (f := f) (L := L) h he hg hf t i s a
  have hv := T.sum (P := (arena R).pair ((R t).pair (arena R)))
    (A := fun a => family E a ⊗ₖ table L f t i s a) (fun a => T.pair (he' a) (hn a))
  exact T.move (Center.order (arena R) (R t) (arena R)) hv

end Replay.System

end Holant.Pauli

