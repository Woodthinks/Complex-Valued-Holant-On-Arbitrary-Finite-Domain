import Holant.ClassicalArrayTable

/-!
# Controlled physical generation of a slot table

Two extra copies of the sector projector are supplied by the original
classical control. The two exchanges and all marginal operations are
ordinary placement operations, uniformly in the selected label.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Spread

open Change Conditional Mixing Assembly

variable {X Y J Z C D : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {E : J → Op X}
  {P : Placement C D X} {Q : Placement C D Y} {U : Placement C D Z}

omit [DecidableEq Y] [DecidableEq D] [Nonempty D] in
theorem apply_gate {B : Op Y} {W : J → Op Y} (hg : Q.Allows S B)
    (hx : P.Allows S 1) (h : (P.pair Q).Allows S (Register.control E W)) :
    (P.pair Q).Allows S (Register.control E (fun j => B * W j * B)) := by
  have ht := hx.pair hg
  have hf := (ht.mul h).mul ht
  simp only [Register.control,Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one] at hf
  exact hf

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq D] [Nonempty D] in
theorem repack {W : J → Op Y} {e : Z ≃ Y} (he : Placement.Order U Q e)
    (h : (P.pair Q).Allows S (Register.control E W)) :
    (P.pair U).Allows S (Register.control E (fun j => (W j).submatrix e e)) := by
  have hg := ((same P).parallel he).move h
  rw [control_move] at hg
  exact hg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Y]
  [DecidableEq D] [Nonempty D] in
theorem close {W : J → Op (Y × Z)}
    (h : (P.pair (Q.pair U)).Allows S (Register.control E W)) :
    (P.pair Q).Allows S (Register.control E (fun j => left (W j))) := by
  have hg := ((assoc P Q U).move h).left
  rw [control_left] at hg
  exact hg

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem move_across (P : Placement C D X) (Q : Placement C D Y) (U : Placement C D Z) :
    Placement.Order ((P.pair Q).pair U) ((P.pair U).pair Q) (across X Y Z) :=
  ((assoc P Q U).seq ((same P).parallel (Conditional.swap Q U))).seq (assoc P U Q).inverse

theorem physical (H : Physical S) (he : Sectors E)
    (hc : (P.pair P).Allows S (Register.control E E)) {F T : Op (X × X)}
    (hf : (P.pair P).Allows S F) (ht : (P.pair P).Allows S T)
    {M : J → Op X} (hm : (P.pair P).Allows S (Register.control E M)) :
    (P.pair (P.pair P)).Allows S
      (Register.control E (fun j => state F T (E j) (M j))) := by
  have hx : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have h1 := apply_gate ht hx (fiber H he hm hc)
  have h2 := repack (assoc P P P) (fiber H he hc h1)
  have h3 := apply_gate (hf.pair hx) hx h2
  exact close (repack (move_across P P P) h3)

variable {H : Type} [Fintype H] [DecidableEq H] {B J' : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J' t)] {E' : ∀ t, J' t → Op (B t)} {L : ∀ t, Grid (E' t)}
  {f : Config B → ℂ} {P' : ∀ t, Placement C D (B t)}
  (t : H)

omit [∀ t, DecidableEq (B t)] [∀ t, Fintype (B t)] [DecidableEq Y] [Fintype Y]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem align (P' : ∀ t, Placement C D (B t)) (Q : Placement C D Y) :
    Placement.Order (((P' t).pair Q).pair (space P' {t}ᶜ)) ((arena P').pair Q)
      (Slot.Array.align B Y t) :=
  (move_across (P' t) Q (space P' {t}ᶜ)).seq
    (((single P' t).split_order (view P' _)).inverse.parallel (same Q))

theorem table_gate (k : Physical S) (h : ∀ u, Sectors (E' u))
    (hc : ∀ u, ((P' u).pair (P' u)).Allows S (Register.control (E' u) (E' u)))
    (hg : ∀ u s, ((P' u).pair (P' u)).Allows S ((L u).gate s))
    (hf : Available P' S f) (i : (L t).I) (s : Finset (Slot.Array.Positions L)) :
    ((arena P').pair ((P' t).pair (arena P'))).Allows S
      (Register.control (family E') (Slot.Array.table L f t i s)) := by
  have hh := physical k (family_sectors h) (copied_family k hc)
    (Slot.Array.available L k hg {(⟨t,i⟩ : Slot.Array.Positions L)})
    (Slot.Array.available L k hg s) (conditioned k h hc hf)
  exact close (repack (align t P' (arena P')) hh)

end Slot.Spread

end Holant.Pauli

