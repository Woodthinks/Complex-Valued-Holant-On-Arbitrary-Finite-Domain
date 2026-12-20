import Holant.ClassicalRegisteredDiagonal
import Holant.ResidueRegisteredReached
import Holant.MachineFuseChoices
import Holant.MachineFuseSpots

/-! A marked mask passes through a dual pair in either direction.
The reverse packet uses the transpose of the active representatives. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {t : N.Sources}
  [DecidableEq D] [Nonempty D] [∀ p,DecidableEq (B p)]
  (U : N.Profile t.val) (W : N.Profile (N.σ t.val)) (H : Physical S)

def reflectedPacket (i : U.L.I) (j : U.J) (T : U.Packet j i) :
    (U.reverse (t := t)).Packet j i where
  n := T.n
  group := T.group
  T := T.T.transposed
  size := T.size
  physical := by
    obtain ⟨h,g⟩ := T.physical
    exact ⟨h,(History.copies_turn (h := h) (U := Slot.chart (U.L.V j) i) (N.dual t.val) T.T).mpr g⟩

omit [DecidableEq D] [Nonempty D] [(p : (v : V) × I v) → DecidableEq (B p)] in
theorem diagonal_reverse (i : U.L.I) (j : U.J) (T : U.Packet j i) :
    (U.reverse (t := t)).diagonal i j (U.reflectedPacket (t := t) i j T) =
      mirror (packedTurn (packedTurn (N.e t.val))) (U.diagonal i j T) := by
  unfold diagonal
  change (∑ a,outer (packetLine (Sites.reverse (N.e t.val) (U.L.position i j)) T.T.transposed a)) = _
  exact turned_diagonal (N.e t.val) (U.L.position i j) T.T (U.L.position_iso i j)

include H in
theorem mask_reverse (i : U.L.I) (f : U.J → Prop)
    (m : ∀ j,f j → U.Marked j i)
    (r : ∀ j,f j → (U.reverse (t := t)).Marked j i) :
    (U.reverse (t := t)).mask i f r =
      fun j => mirror (packedTurn (packedTurn (N.e t.val))) (U.mask i f m j) := by
  funext j
  change U.J at j
  by_cases live : f j
  · let T := U.recover j i (m j live)
    let R := U.reflectedPacket (t := t) i j T
    exact ((U.reverse (t := t)).mask_true i H r live R).trans
      ((U.diagonal_reverse (t := t) i j T).trans
        (congrArg (mirror (packedTurn (packedTurn (N.e t.val)))) (U.mask_true i H m live T).symm))
  exact ((U.reverse (t := t)).mask_false i r live).trans
    ((turned_scalar (N.e t.val) (U.L.position i j)).trans
      (congrArg (mirror (packedTurn (packedTurn (N.e t.val)))) (U.mask_false i m live).symm))

include H in
theorem realize_reverse_iff (i : U.L.I) (f : U.J → Prop) :
    (U.reverse (t := t)).Realizes i f ↔ U.Realizes i f := by
  constructor
  · rintro ⟨r,g⟩
    let m := fun j h => (U.mirror_mark (t := t) j i).mp (r j h)
    refine ⟨m,(doubleControl_turn (N.dual t.val) U.E (U.mask i f m)).mp ?_⟩
    rw [U.mask_reverse H i f m r] at g
    exact g
  rintro ⟨m,g⟩
  let r := fun j h => (U.mirror_mark (t := t) j i).mpr (m j h)
  refine ⟨r,?_⟩
  rw [U.mask_reverse H i f m r]
  exact (doubleControl_turn (N.dual t.val) U.E (U.mask i f m)).mpr g

def flipIndex {U : N.Profile t.val} {W : N.Profile (N.σ t.val)}
    (d : W = U.reverse (t := t)) : U.L.I ≃ W.L.I := d.symm ▸ Equiv.refl _

def flipLabel {U : N.Profile t.val} {W : N.Profile (N.σ t.val)}
    (d : W = U.reverse (t := t)) : U.J ≃ W.J := d.symm ▸ Equiv.refl _

include H in
theorem realize_flip_iff (d : W = U.reverse (t := t)) (i : U.L.I) (f : U.J → Prop) :
    W.Realizes (flipIndex d i) (fun u => f ((flipLabel d).symm u)) ↔ U.Realizes i f := by
  subst W
  exact U.realize_reverse_iff H i f

end Holant.Pauli.Sites.Profile
