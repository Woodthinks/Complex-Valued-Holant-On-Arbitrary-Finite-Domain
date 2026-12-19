import Holant.ManyAction

/-! Hilbert--Schmidt norm on the edge operator and compactness of sublevels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Gauge
variable {X : Type} [Fintype X]

def pair (T S : M X) := ∑ x, ∑ y, star (T x y) * S x y
def normSq (T : M X) := ∑ x, ∑ y, Complex.normSq (T x y)

theorem pair_eq (T S : M X) : pair T S = trace (Tᴴ * S) := by
  simp only [pair,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [Finset.sum_comm]

theorem pair_self (T : M X) : pair T T = (normSq T : ℂ) := by
  simp only [pair,normSq,Complex.ofReal_sum,Complex.star_def,mul_comm,Complex.mul_conj]

theorem pair_smul (T S : M X) (c : ℂ) : pair T (c • S) = c * pair T S := by
  simp only [pair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm c]

theorem pair_re (T S : M X) :
    normSq (S-T) = normSq T + normSq S - 2 * (pair T S).re := by
  simp only [normSq,pair,Complex.re_sum,Matrix.sub_apply,Complex.normSq_sub,Complex.star_def,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem pair_bound (T S : M X) (h : normSq S ≤ normSq T) : ‖pair T S‖ ≤ normSq T := by
  have ht : ‖pair T S‖ ≤ ∑ x, ∑ y, (Complex.normSq (T x y) + Complex.normSq (S x y)) / 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_mul,norm_star,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖T i j‖ - ‖S i j‖)]
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at ht
  unfold normSq at *
  linarith

theorem norm_cont : Continuous (normSq (X := X)) := by
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
  exact Complex.continuous_normSq.comp (continuous_id'.matrix_elem x y)

theorem norm_nonneg (T : M X) : 0 ≤ normSq T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem entry_le (T : M X) (x y : X) : Complex.normSq (T x y) ≤ normSq T :=
  (Finset.single_le_sum (f := fun j => Complex.normSq (T x j))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, Complex.normSq (T i j))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x))

theorem norm_zero (T : M X) : normSq T = 0 ↔ T = 0 := by
  refine ⟨fun h => Matrix.ext (fun x y => Complex.normSq_eq_zero.mp
    (le_antisymm ((entry_le T x y).trans h.le) (Complex.normSq_nonneg _))),?_⟩
  rintro rfl
  simp [normSq]

theorem compact_sublevel (c : ℝ) : IsCompact {T : M X | normSq T ≤ c} := by
  let disks := fun _ : X => Metric.closedBall (0 : ℂ) (Real.sqrt c)
  have h : IsCompact (Set.univ.pi disks) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have k : IsCompact (Set.univ.pi fun _ : X => Set.univ.pi disks) :=
    isCompact_univ_pi (fun _ => h)
  have hh : Continuous (Matrix.of (m := X) (n := X) (α := ℂ)) := continuous_id'
  refine (k.image hh).of_isClosed_subset (isClosed_le norm_cont continuous_const) ?_
  intro U hU
  refine ⟨U,?_,rfl⟩
  intro x _ y _
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  exact Real.le_sqrt_of_sq_le (by rw [← Complex.normSq_eq_norm_sq];exact (entry_le U x y).trans hU)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem minimum (T : Op C D) :
    ∃ U ∈ closure (orbit T), ∀ V ∈ closure (orbit T), normSq U ≤ normSq V := by
  let S := closure (orbit T) ∩ {U | normSq U ≤ normSq T}
  have hS : IsCompact S := (compact_sublevel _).inter_left isClosed_closure
  have ht : T ∈ S := ⟨subset_closure (mem_orbit T),show normSq T ≤ normSq T from le_rfl⟩
  obtain ⟨U,hu,g⟩ := hS.exists_isMinOn ⟨T,ht⟩ norm_cont.continuousOn
  refine ⟨U,hu.1,fun V hv => ?_⟩
  rcases le_total (normSq V) (normSq T) with h|h
  · exact g (show V ∈ S from ⟨hv,h⟩)
  exact (g ht).trans h

end Holant.Many
