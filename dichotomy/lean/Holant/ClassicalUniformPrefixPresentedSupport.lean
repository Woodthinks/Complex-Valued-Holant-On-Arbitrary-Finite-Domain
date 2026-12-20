import Holant.ClassicalUniformPrefixScale
import Holant.ClassicalUniformPrefixGram

/-! The physical supported filter on a padded window is the isometric
image of the supported filter on its intrinsic density. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y A B E F : Type}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] [Nonempty F]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (E × F) ℂ}

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [DecidableEq A] [Nonempty B] [DecidableEq E] [Nonempty F] in
theorem present_scale (R : Op (A × E)) (c : ℂ) :
    present U V (c • R) = c • present U V R := by
  rw [present,present,← expand_scalar]
  congr 1
  ext ⟨⟨a,b⟩,⟨e,f⟩⟩ ⟨⟨a',b'⟩,⟨e',f'⟩⟩
  simp only [Slot.padded_apply,Matrix.smul_apply,smul_eq_mul]
  ring

omit [DecidableEq Y] [Nonempty B] in
theorem presented_inverse_root (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {R : Op (A × E)} (positive : R.PosSemidef) (marginal : (left R).PosDef) :
    powerAt (left_pos (present_pos U V positive)) (-(1/2)) =
      Slot.action U ((Real.sqrt (Fintype.card F) : ℂ)⁻¹ • (root (left R))⁻¹) := by
  have count : 0 < (Fintype.card F : ℂ) := by
    exact_mod_cast Fintype.card_pos
  have scaled : ((Fintype.card F : ℂ) • left R).PosDef := marginal.smul count
  have padded := scaled.kronecker (Matrix.PosDef.one : (1 : Op B).PosDef)
  have leftFormula : left (present U V R) =
      expand U (((Fintype.card F : ℂ) • left R) ⊗ₖ (1 : Op B)) := by
    rw [present,left_expand U hv,Slot.padded_left,expand_scalar,Matrix.smul_kronecker,expand_scalar]
  calc
    _ = powerAt (expand_pos U padded.posSemidef) (-(1/2)) :=
      History.power_eq _ _ leftFormula _
    _ = expand U (powerAt padded.posSemidef (-(1/2))) :=
      powerAt_expand _ _ hu rfl _
    _ = _ := by
      have scale := inverse_root_positive_scale marginal (c := (Fintype.card F : ℝ))
        (Nat.cast_pos.mpr Fintype.card_pos)
      rw [Complex.ofReal_natCast] at scale
      rw [powerAt_inv_root padded,History.inverse_root scaled,scale]
      rfl

omit [Fintype X] [DecidableEq X] in
theorem raw_expand_lift (T : Op (A × A)) :
    expand (raw U) T = ((factor B)⁻¹ * star ((factor B)⁻¹)) • expand (lift U) T := by
  have live : factor B ≠ 0 := (Slot.Hilbert.pos (B := B)).ne'
  have rawFormula : raw U = (factor B)⁻¹ • lift U := by
    rw [lift,smul_smul,inv_mul_cancel₀ live,one_smul]
  simp only [rawFormula,Channel.expand,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  rw [mul_comm (star _)]

omit [DecidableEq Y] in
theorem presented_filtered_support (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {R : Op (A × E)} (positive : R.PosSemidef) (marginal : (left R).PosDef) :
    powerAt (positivity (present U V R)
      (powerAt (left_pos (present_pos U V positive)) (-(1/2)))) 0 =
      expand (lift U) (powerAt (positivity R (root (left R))⁻¹) 0) := by
  let d : ℂ := (Real.sqrt (Fintype.card F) : ℂ)⁻¹
  let K := (root (left R))⁻¹
  let T := filtered R (d • K)
  let q : ℂ := (Fintype.card F : ℂ) * ((factor B)⁻¹ * star ((factor B)⁻¹))
  have dLive : d ≠ 0 := inv_ne_zero (by exact_mod_cast
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne')
  have factorLive : factor B ≠ 0 := (Slot.Hilbert.pos (B := B)).ne'
  have qLive : q ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (mul_ne_zero (inv_ne_zero factorLive) (star_ne_zero.mpr (inv_ne_zero factorLive)))
  have eq : filtered (present U V R)
      (powerAt (left_pos (present_pos U V positive)) (-(1/2))) =
        q • expand (lift U) T := by
    rw [presented_inverse_root hu hv positive marginal,Slot.Hilbert.filter hu hv,
      raw_expand_lift,smul_smul]
  have scaled : (q • expand (lift U) T).PosSemidef := by
    rw [← eq]
    exact positivity _ _
  have expanded : (expand (lift U) T).PosSemidef := expand_pos _ (positivity R (d • K))
  calc
    _ = powerAt scaled 0 := History.power_eq _ _ eq 0
    _ = powerAt expanded 0 := Pauli.powerAt_zero_smul expanded qLive scaled
    _ = expand (lift U) (powerAt (positivity R (d • K)) 0) :=
      powerAt_expand _ _ (Slot.Hilbert.iso hu) rfl 0
    _ = _ := by
      have unscaled := filtered_scaled_support R K (c := (1 : ℂ)) (d := d) one_ne_zero dLive
      have same : filtered R (d • K) = filtered ((1 : ℂ) • R) (d • K) := by rw [one_smul]
      exact congrArg (expand (lift U)) ((History.power_eq (positivity R (d • K))
        (positivity ((1 : ℂ) • R) (d • K)) same 0).trans unscaled)

omit [DecidableEq Y] in
theorem scaled_presented_filtered_support (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {R : Op (A × E)} (positive : R.PosSemidef) (marginal : (left R).PosDef)
    {c : ℝ} (hc : 0 < c) :
    let target := (c : ℂ) • present U V R
    let targetPositive := (present_pos U V positive).smul (by exact_mod_cast hc.le)
    powerAt (positivity target (powerAt (left_pos targetPositive) (-(1/2)))) 0 =
      expand (lift U) (powerAt (positivity R (root (left R))⁻¹) 0) := by
  have hc' : 0 < (c : ℂ) := by exact_mod_cast hc
  have scaledMarginal : (left ((c : ℂ) • R)).PosDef := by
    rw [left_smul]
    exact marginal.smul hc'
  have result := presented_filtered_support hu hv (positive.smul hc'.le) scaledMarginal
  have transfer {M N : Op (X × Y)} (p : M.PosSemidef) (q : N.PosSemidef)
      (eq : M = N) :
      powerAt (positivity M (powerAt (left_pos p) (-(1/2)))) 0 =
        powerAt (positivity N (powerAt (left_pos q) (-(1/2)))) 0 := by
    subst N
    rfl
  have liftEq := transfer (present_pos U V (positive.smul hc'.le))
    ((present_pos U V positive).smul hc'.le) (present_scale R (c : ℂ))
  refine liftEq.symm.trans (result.trans ?_)
  have inner := scaled_density_filtered_support positive marginal hc
  rw [powerAt_inv_root scaledMarginal] at inner
  exact congrArg (expand (lift U)) inner

theorem scaled_joint_filtered_support
    {Z G H : Type} [Fintype Z] [DecidableEq Z] [Fintype G] [DecidableEq G]
    [Fintype H] [DecidableEq H] [Nonempty H]
    (W : Matrix Z (G × H) ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hw : Wᴴ * W = 1) {R : Op ((A × E) × G)}
    (positive : R.PosSemidef) (marginal : (left R).PosDef) {c : ℝ} (hc : 0 < c) :
    let target := (c : ℂ) • present (joint U V) W R
    let targetPositive := (present_pos (joint U V) W positive).smul (by exact_mod_cast hc.le)
    (powerAt (positivity target (powerAt (left_pos targetPositive) (-(1/2)))) 0).submatrix
        (Mixing.weave X X Y Y) (Mixing.weave X X Y Y) =
      expand (lift U ⊗ₖ lift V)
        ((powerAt (positivity R (root (left R))⁻¹) 0).submatrix
          (Mixing.weave A A E E) (Mixing.weave A A E E)) := by
  dsimp only
  rw [scaled_presented_filtered_support (joint_iso hu hv) hw positive marginal hc,
    Slot.Spread.reorder _ _ (Mixing.weave X X Y Y) (Mixing.weave A A E E),lift_joint]

end Holant.Pauli.History
