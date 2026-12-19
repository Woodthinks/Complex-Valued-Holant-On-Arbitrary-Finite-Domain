import Holant.MatchedProjection
import Holant.MatchedSpectral

/-! A matched channel preserves the centralizers of its faithful marginals. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

theorem Frame.trace_off_diagonal {I : Type} [Fintype I] [DecidableEq I]
    (F : Frame X I) (w : I → ℂ) (D : Op X)
    (hc : Commute D (F.diagonal w)) (a d : I) (hne : w a ≠ w d) :
    trace (F.unit a d * D) = 0 := by
  let E := F.unit a d
  have he : w a * trace (E * D) = w d * trace (E * D) := by
    calc
      _ = trace (F.diagonal w * (E * D)) := by
        rw [← Matrix.mul_assoc,F.diagonal_mul,Matrix.smul_mul,Matrix.trace_smul]
        rfl
      _ = _ := by
        rw [trace_mul_comm,Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,F.mul_diagonal,
          Matrix.smul_mul,Matrix.trace_smul]
        rfl
  exact (mul_eq_zero.mp (show (w a - w d) * trace (E * D) = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

variable [DecidableEq X] [DecidableEq Y]
namespace Blocks
variable (M : Blocks X Y)

omit [DecidableEq Y] in
theorem read_zero {D : Op Y} (hc : Commute D (sigma (adj M.kraus)))
    (i : Fin M.n) (a d : M.A i) (hne : (M.eta i).mass a ≠ (M.eta i).mass d) :
    M.read D i a d = 0 := by
  have he : sigma (adj M.kraus) = M.R.bar.diagonal M.rightWeight :=
    Eq.trans (M.applyK_reverse 1).symm M.reverse.sigma_eq
  rw [he] at hc
  apply sum_eq_zero
  intro c _
  rw [M.R.bar.trace_off_diagonal M.rightWeight D hc, mul_zero]
  simp only [rightWeight]
  exact fun e => hne.symm (mul_left_cancel₀ (M.p.mass_ne_zero i)
    (mul_right_cancel₀ ((M.theta i).mass_ne_zero c) e))

theorem phi_central (h : Supported M.kraus)
    {D : Op Y} (hc : Commute D (sigma (adj M.kraus))) :
    Commute (phi M.kraus D) (sigma M.kraus) := by
  rw [Commute,SemiconjBy,M.phi_formula h,M.sigma_eq]
  simp only [Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
  by_cases he : (M.eta i).mass a = (M.eta i).mass d
  · simp only [Matrix.smul_mul,Matrix.mul_smul,shared,Matrix.sum_mul,Matrix.mul_sum,
      Frame.diagonal_mul,Frame.mul_diagonal,leftWeight,he]
  rw [M.read_zero hc i a d he,zero_smul,Matrix.zero_mul,Matrix.mul_zero]

end Blocks

variable {V : K → Matrix X Y ℂ}
theorem Matched.central (hm : Matched (choi V)) (h : Supported V)
    {D : Op Y} (hc : Commute D (sigma (adj V))) :
    Commute (phi V D) (sigma V) := by
  obtain ⟨M,he⟩ := hm
  change choi M.kraus = _ at he
  rw [← phi_congr he, sigma,← applyK_congr he]
  rw [sigma,← applyK_congr (choi_adj_congr he)] at hc
  exact M.phi_central ((supported_iff he).mpr h) hc

end Holant.Channel
