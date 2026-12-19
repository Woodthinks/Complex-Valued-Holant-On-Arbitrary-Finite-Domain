import Holant.ClassicalHistoryIncidence
import Holant.ClassicalHilbertGram

/-!
# Register extraction on padded windows

A singular ambient marginal gives the inverse root on the live
matrix factor. Only the nonzero spectator dimensions are divided out.
The support of the filtered Gram is the embedded change register.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Mixing Physical Slot.Hilbert

variable {C D X Y A B E F : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Nonempty F]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (E × F) ℂ}
  {P : Placement C D X} {Q : Placement C D Y}
  {h : History S} (H : Physical S)

omit [Nonempty B] in
theorem inverse_root {M : Op A} (hm : M.PosDef) :
    (root (M ⊗ₖ (1 : Op B)))⁻¹ = (root M)⁻¹ ⊗ₖ (1 : Op B) := by
  have ht := hm.kronecker (Matrix.PosDef.one : (1 : Op B).PosDef)
  have he : root (M ⊗ₖ (1 : Op B)) = root M ⊗ₖ (1 : Op B) := by
    apply (CFC.sqrt_eq_iff _ _ ht.posSemidef.nonneg
      ((root_psd M).kronecker Matrix.PosSemidef.one).nonneg).mpr
    rw [← Matrix.mul_kronecker_mul,root_sq hm.posSemidef,Matrix.one_mul]
  apply (root_pd ht).isUnit.mul_right_inj.mp
  rw [Matrix.mul_nonsing_inv _ (root_det ht),he,← Matrix.mul_kronecker_mul,
    Matrix.mul_nonsing_inv _ (root_det hm),Matrix.one_mul,Matrix.one_kronecker_one]

include H in
omit [Nonempty B] [DecidableEq Y] in
theorem marginal {R : Op (A × E)} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hg : h.Has (P.pair Q) (present U V R)) (hp : (left R).PosDef) :
    h.Has P (Slot.action U (root (left R))⁻¹) := by
  have hx := hg.left
  rw [present,left_expand U hv,Slot.padded_left,expand_scalar] at hx
  have hn : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hr := hx.smul (Fintype.card F : ℂ)⁻¹
  rw [inv_smul_smul₀ hn] at hr
  have hk := hp.kronecker (Matrix.PosDef.one : (1 : Op B).PosDef)
  have hf := hr.power H (expand_pos U hk.posSemidef) (-(1/2))
  rw [powerAt_expand _ hk.posSemidef hu rfl,powerAt_inv_root hk,inverse_root hp] at hf
  exact hf

include H in
omit [Nonempty B] in
theorem extracted {R : Op (A × E)} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hg : h.Has (P.pair Q) (present U V R)) (hr : R.PosSemidef) (hp : (left R).PosDef) :
    h.Has (matrices P) (expand (lift U) (filtered R (root (left R))⁻¹)) := by
  have hh := marginal H hu hv hg hp
  have he : (Slot.action U (root (left R))⁻¹)ᴴ = Slot.action U (root (left R))⁻¹ := by
    rw [Slot.action_star,Matrix.conjTranspose_nonsing_inv,root_star]
  have hf := hg.filtered H (present_pos U V hr).isHermitian hh he
  rw [Slot.Hilbert.filter hu hv] at hf
  have hk := hf.smul (Fintype.card F : ℂ)⁻¹
  have hn : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [inv_smul_smul₀ hn] at hk
  rw [lift,Channel.expand,Matrix.conjTranspose_smul,Slot.Hilbert.real,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul]
  exact (hk.smul _).smul _

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq D] [Nonempty D] in
theorem regroup {M : Op ((X × Y) × (X × Y))}
    (hg : h.Has (matrices (P.pair Q)) M) :
    h.Has ((matrices P).pair (matrices Q))
      (M.submatrix (weave X X Y Y) (weave X X Y Y)) := by
  unfold matrices at hg
  rw [dual_pair] at hg
  let g := Physical.position X Y
  exact hg.move (Placement.arrange (positions P Q)
    (weave_layout (g (false,false)) (g (false,true)) (g (true,false)) (g (true,true))))

end History

end Holant.Pauli

