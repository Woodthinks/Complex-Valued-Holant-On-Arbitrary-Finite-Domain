import Holant.ClassicalHistoryFilter

/-!
# The first change under classical conditioning

The uncompressed change test uses three physical wires carrying the
selected position, an old independent set and a new neighbour. The
resulting register and its equality test use only the selected wire.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Mixing Physical Slot.Hilbert

variable {C D X Y Z A B E F K L : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype K] [DecidableEq K] [Fintype L] [DecidableEq L] [Nonempty L]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (E × F) ℂ} {W : Matrix Z (K × L) ℂ}
  {P : Placement C D X} {Q : Placement C D Y} {T : Placement C D Z}
  {h : History S} (H : Physical S)
  {R : Op ((A × E) × K)} {M : Op A} {N : Op E} {J : Op K}

include H in
theorem window_gate (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (hg : h.Has ((P.pair Q).pair T) (present (joint U V) W R)) (hr : R.PosSemidef)
    (hm : M.PosDef) (hn : N.PosDef) (hp : left R = M ⊗ₖ N) :
    h.Has ((matrices P).pair (matrices Q))
      (expand (lift U ⊗ₖ lift V) (Change.register R (root M) (root N))) := by
  have hx : (left R).PosDef := hp.symm ▸ hm.kronecker hn
  have he : root (left R) = root M ⊗ₖ root N := by
    apply (CFC.sqrt_eq_iff _ _ hx.posSemidef.nonneg
      ((root_psd M).kronecker (root_psd N)).nonneg).mpr
    rw [← Matrix.mul_kronecker_mul,root_sq hm.posSemidef,root_sq hn.posSemidef,hp]
  have hs : ((root M ⊗ₖ root N)⁻¹)ᴴ = (root M ⊗ₖ root N)⁻¹ := by
    rw [← he,Matrix.conjTranspose_nonsing_inv,root_star]
  have hz := regroup (extracted H (joint_iso hu hv) hw hg hr hx)
  rw [Slot.Spread.reorder _ _ _ (weave A A E E),lift_joint,he] at hz
  have ht : Change.positive R (root M) (root N) =
      (filtered R (root M ⊗ₖ root N)⁻¹).submatrix (weave A A E E) (weave A A E E) :=
    gram_matrix hs
  rw [← ht] at hz
  have hf := hz.power H (expand_pos _ (Change.positive_psd _ _ _)) 0
  rw [powerAt_expand _ (Change.positive_psd _ _ _) (pair_iso hu hv) rfl] at hf
  exact hf

include H in
theorem at_change [Nonempty A] [Nonempty E]
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (hg : h.Has ((P.pair Q).pair T) (present (joint U V) W R)) (hr : R.PosSemidef)
    (hm : M.PosDef) (hn : N.PosDef) (ht : trace N = 1)
    (hp : left R = M ⊗ₖ N) (hi : Change.skip R = M ⊗ₖ J)
    (hs : Function.Surjective (contraction (Change.reassociate R))) :
    h.Registered P U := by
  have ha := window_gate H hu hv hw hg hr hm hn hp
  have hx := (root_pd hm).isUnit
  have hy := (root_pd hn).isUnit
  have he : left R = (root M * root M) ⊗ₖ (root N * root N) := by
    rw [root_sq hm.posSemidef,root_sq hn.posSemidef,hp]
  refine h.from_register H P hu hv ha (powerAt_pos (Change.positive_psd R _ _) 0)
    (Change.register_live R _ _ hx hy he) ?_ ?_ ?_
  · exact fun _ hc hpos => Change.full_left hpos (Change.register_communicates R _ _ hx hy hc)
      hx hy hs
  · exact fun _ hc => Change.contains_identity (Change.register_communicates R _ _ hx hy hc) he
  exact fun _ hc => Change.unique_left (Change.register_communicates R _ _ hx hy hc)
    hx (by rw [root_sq hn.posSemidef,ht]) (D := J) (by rw [root_sq hm.posSemidef,hi])

end History

end Holant.Pauli

