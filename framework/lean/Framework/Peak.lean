import Framework.RealSpectrum

/-! Real frames and both extreme singular subspaces. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℝ)} {A U : Matrix D D ℝ} {X : Matrix D R ℝ}
variable {w : D → ℝ} {a : ℝ}

omit [DecidableEq D] in
theorem frame_rank (h : Xᵀ*X=1) : (X*Xᵀ).rank=Fintype.card R := by
  have p : (Xᵀ * X).rank=Fintype.card R := by rw [h,rank_one]
  rw [rank_transpose_mul_self] at p
  calc
    _ = (Xᵀ).rank := by simpa only [transpose_transpose] using rank_transpose_mul_self Xᵀ
    _ = _ := by rw [rank_transpose,p]

theorem mode_zero (U : Matrix D D ℝ) : mode U 0 = 0 := by simp [mode]

theorem peak_frame (o : Ortho U) (w : D → ℝ) (a : ℝ) :
    ∃ n, ∃ X : Matrix D (Fin n) ℝ, Xᵀ * X = 1 ∧ X*Xᵀ = mode U (peak w a) := by
  classical
  let E := { i : D // w i = a }
  let e := (Fintype.equivFin E).symm
  let X := Matrix.of fun i j => U i (e j).val
  refine ⟨_,X,?_,?_⟩
  · ext j k
    change (Uᵀ*U) (e j).val (e k).val = (1 : Matrix (Fin _) _ ℝ) j k
    rw [o.left,one_apply,one_apply]
    simp only [Subtype.val_inj,e.injective.eq_iff]
  · ext i j
    let f := fun l => U i l * U j l
    have z := Fintype.sum_equiv e (fun l => f (e l).val) (fun l => f l.val) (fun _ => rfl)
    have q := Finset.sum_subtype (p := fun l => w l = a) (F := inferInstance)
      (Finset.univ.filter fun l => w l = a) (by simp) f
    rw [Finset.sum_filter] at q
    change ∑ l, f (e l).val = _
    rw [z,← q,mode,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal,transpose_apply]
    by_cases h : w l = a <;> simp [peak,h,f]

theorem peak_ne (o : Ortho U) {i : D} (h : w i = a) : mode U (peak w a) ≠ 0 := by
  intro e
  have g := congrFun (o.inj (e.trans (mode_zero U).symm)) i
  simp [peak,h] at g

theorem peak_mul (o : Ortho U) (w : D → ℝ) (a : ℝ) :
    mode U w * mode U (peak w a) = a • mode U (peak w a) := by
  have eq : w * peak w a = a • peak w a := by
    ext i
    by_cases h : w i = a <;> simp [h,peak]
  rw [o.mul,eq,mode,diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem peak_rank (o : Ortho U) (h : 0<a) :
    (mode U (peak w a)).rank ≤ (mode U w).rank := by
  have e : a⁻¹ • (mode U w * mode U (peak w a)) = mode U (peak w a) := by
    rw [peak_mul o,inv_smul_smul₀ h.ne']
  rw [← Matrix.mul_smul] at e
  exact (congrArg Matrix.rank e.symm).le.trans (rank_mul_le_left _ _)

theorem gram_peak [Nonempty D] (h : Closed S) (m : A ∈ S) (ne : A ≠ 0) :
    ∃ P ∈ S, ∃ a : ℝ, 0 < a ∧ P ≠ 0 ∧ P.rank ≤ A.rank ∧ Aᵀ*A*P = a • P ∧
      ∃ n, ∃ X : Matrix D (Fin n) ℝ, Xᵀ * X = 1 ∧ X*Xᵀ=P := by
  obtain ⟨U,o,w,p,e⟩ := gram_form A
  obtain ⟨i,_,l⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have ub := fun j => l j (Finset.mem_univ j)
  have hi : 0 < w i := by
    by_contra! hn
    have hz : w = 0 := funext fun j => le_antisymm ((ub j).trans hn) (p j)
    rw [hz,mode_zero] at e
    exact ne ((Rank.zero_iff A).mp (by rw [← rank_transpose_mul_self A,e,rank_zero]))
  have t := top_mem h o (e ▸ S.mul_mem (h.tr _ m) m) p hi ub
  refine ⟨_,t,_,hi,peak_ne o (i := i) rfl,?_,?_,peak_frame o _ _⟩
  · rw [← rank_transpose_mul_self A,e]
    exact peak_rank o hi
  · rw [e,peak_mul o]

end Holant.Framework.Euclidean
