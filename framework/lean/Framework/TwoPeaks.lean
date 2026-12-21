import Framework.Peak

/-! A half-dimensional exit for an invertible real map with unequal
singular values. The inverse is supplied by interpolation. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℝ)} {A U : Matrix D D ℝ} {w : D → ℝ}

theorem mode_nz (h : IsUnit (mode U w)) (i : D) : w i ≠ 0 := by
  have t := (isUnit_iff_isUnit_det _ |>.mp h).ne_zero
  rw [mode,det_mul,det_mul,det_diagonal] at t
  apply Finset.prod_ne_zero_iff.mp _ i (Finset.mem_univ _)
  intro hz
  exact t (by rw [hz,mul_zero,zero_mul])

theorem Ortho.inv (o : Ortho U) (p : ∀ i, 0 < w i) :
    (mode U w)⁻¹=mode U w⁻¹ := by
  apply inv_eq_right_inv
  have e : w*w⁻¹=1 := funext fun i => mul_inv_cancel₀ (p i).ne'
  rw [o.mul,e,o.one]

theorem two_peaks [Nonempty D] (h : Closed S) (m : A ∈ S) (u : IsUnit A)
    (mi : (Aᵀ*A)⁻¹ ∈ S) (diff : ¬ ∃ c : ℝ, Aᵀ*A=c • (1 : Matrix D D ℝ)) :
    ∃ P ∈ S, P ≠ 0 ∧ 2*P.rank ≤ Fintype.card D := by
  obtain ⟨U,o,w,p,e⟩ := gram_form A
  obtain ⟨i,_,ub⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨j,_,lb⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have le (k) := lb k (Finset.mem_univ k)
  have ge (k) := ub k (Finset.mem_univ k)
  have neq : w i ≠ w j := by
    intro he
    have eq : w=fun _ => w i := funext fun k =>
      le_antisymm (ge k) (he.le.trans (le k))
    exact diff ⟨w i,by rw [e,eq,o.scalar]⟩
  have t : IsUnit Aᵀ := by rw [isUnit_iff_isUnit_det,det_transpose]; exact
    (isUnit_iff_isUnit_det _).mp u
  have v : IsUnit (mode U w) := e ▸ t.mul u
  have pos (k) := (p k).lt_of_ne (mode_nz v k).symm
  rw [e,o.inv pos] at mi
  have g := top_mem h o (e ▸ S.mul_mem (h.tr _ m) m) p (pos i) ge
  have k := top_mem h o mi (fun l => inv_nonneg.mpr (p l)) (inv_pos.mpr (pos j))
    (fun l => inv_anti₀ (pos j) (le l))
  have z : peak w (w i) * peak w⁻¹ (w j)⁻¹ = 0 := by
    funext l
    by_cases el : w l=w i <;> simp [el,peak,neq]
  have b := rank_add_rank_le_card_of_mul_eq_zero
    (show mode U (peak w (w i)) * mode U (peak w⁻¹ (w j)⁻¹) = 0 by
      rw [o.mul,z,mode_zero])
  have g0 := peak_ne o (w := w) (i := i) rfl
  have k0 := peak_ne o (w := w⁻¹) (i := j) (a := (w j)⁻¹) rfl
  rcases le_total (mode U (peak w (w i))).rank (mode U (peak w⁻¹ (w j)⁻¹)).rank with c|c
  · exact ⟨_,g,g0,by omega⟩
  · exact ⟨_,k,k0,by omega⟩

end Holant.Framework.Euclidean
