import Holant.SixMatched

/-! On a matched state the two normalizations in the ambient channel
cancel on every shared matrix unit, including on a proper support. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Blocks
open Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

theorem shared_adj (i : Fin M.n) (a d : M.A i) :
    (M.shared i a d)ᴴ = M.shared i d a := by
  simp only [shared,Matrix.conjTranspose_sum,Frame.unit_star]

variable [DecidableEq X] [DecidableEq Y]

theorem support_units (s t : M.AB) :
    powerAt (sigma_pos M.kraus) 0 * M.L.unit s t = M.L.unit s t := by
  have he := congrArg (fun T : Op X => T * M.L.unit s t)
    (powerAt_support (sigma_pos M.kraus)).fixed
  have hs : sigma M.kraus * M.L.unit s t = M.leftWeight s • M.L.unit s t := by
    rw [M.sigma_eq, Frame.diagonal_mul]
  have hn : M.leftWeight s ≠ 0 := by
    rw [← M.amplitude_sq,amplitude]
    exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (M.p.coeff_ne_zero _)
      ((M.eta _).coeff_ne_zero _)) ((M.beta _).coeff_ne_zero _))
  change powerAt (sigma_pos M.kraus) 0 * sigma M.kraus * M.L.unit s t = _ at he
  rw [Matrix.mul_assoc,hs,Matrix.mul_smul] at he
  exact smul_right_injective _ hn he

theorem support_shared (i : Fin M.n) (a d : M.A i) :
    powerAt (sigma_pos M.kraus) 0 * M.shared i a d = M.shared i a d := by
  simp only [shared,Matrix.mul_sum,M.support_units]

theorem support_other (i : Fin M.n) (a d : M.A i) :
    M.shared i a d * powerAt (sigma_pos M.kraus) 0 = M.shared i a d := by
  have he := congrArg Matrix.conjTranspose (M.support_shared i d a)
  rwa [Matrix.conjTranspose_mul,(powerAt_support _).hermitian,M.shared_adj] at he

theorem ambient_formula (D : Op Y) :
    ambientPhi M.kraus D =
      ∑ i, ∑ a : M.A i, ∑ d : M.A i, M.read D i a d • M.shared i a d := by
  have hl : normalizer M.kraus * root (sigma M.kraus) = powerAt (sigma_pos M.kraus) 0 := by
    rw [normalizer,← powerAt_root (sigma_pos M.kraus),powerAt_mul,neg_add_cancel]
  have hr : root (sigma M.kraus) * normalizer M.kraus = powerAt (sigma_pos M.kraus) 0 := by
    rw [normalizer,← powerAt_root (sigma_pos M.kraus),powerAt_mul,add_neg_cancel]
  rw [ambientPhi,M.original_formula,gamma,← Matrix.mul_assoc,← Matrix.mul_assoc,hl,
    Matrix.mul_assoc _ (root _),hr]
  simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
    M.support_shared,M.support_other]

theorem ambient_reverse (D : Op X) :
    ambientPhi (adj M.kraus) D = ambientPhi M.reverse.kraus D := by
  have he : sigma M.reverse.kraus = sigma (adj M.kraus) := M.applyK_reverse 1
  have ht : normalizer M.reverse.kraus = normalizer (adj M.kraus) := by
    unfold normalizer
    congr 1
  rw [ambientPhi,ambientPhi,ht,M.applyK_reverse]

theorem ambient_shared (i : Fin M.n) (u v : M.A i) :
    ambientPhi M.kraus (M.reverse.shared i u v) = M.shared i u v := by
  rw [M.ambient_formula, Finset.sum_eq_single i]
  · simp [M.read_same, ite_smul]
  · intro j _ hji
    simp only [M.read_ne j i hji, zero_smul, Finset.sum_const_zero]
  · simp

theorem ambient_fixed (i : Fin M.n) (u v : M.A i) :
    ambientS M.kraus (M.shared i u v) = M.shared i u v := by
  have he := M.reverse.ambient_shared i u v
  have hu : M.reverse.reverse.shared i u v = M.shared i u v := by
    change (∑ b : M.B i, M.L.bar.bar.unit ⟨i,u,b⟩ ⟨i,v,b⟩) = M.shared i u v
    rw [Frame.bar_bar]
    rfl
  rw [hu] at he
  rw [ambientS,M.ambient_reverse,he,M.ambient_shared]

end Holant.Channel.Blocks
