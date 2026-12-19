import Holant.MatchedSpectral

/-! In a normalized matched state a spectral lower bound for each
marginal gives their product as a spectral lower bound for the state. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped Classical MatrixOrder ComplexOrder

private theorem mass_nonneg {I : Type} [Fintype I] (a : Amplitudes I) (i : I) : 0 ≤ a.mass i :=
  pow_nonneg (Complex.nonneg_iff.mpr ⟨(a.positive i).le,rfl⟩) _

private theorem mass_le_one {I : Type} [Fintype I] (a : Amplitudes I) (i : I) : a.mass i ≤ 1 := by
  rw [← a.total]
  exact Finset.single_le_sum (fun j _ => mass_nonneg a j) (Finset.mem_univ i)

namespace Frame

variable {X Y I J : Type} [Fintype X] [Fintype Y] [DecidableEq I] [DecidableEq J]

private def tensorFrame (A : Frame X I) (B : Frame Y J) : Frame (X × Y) (I × J) where
  vec i p := A.vec i.1 p.1 * B.vec i.2 p.2
  orth i j := by
    have he : (star (fun p : X × Y => A.vec i.1 p.1 * B.vec i.2 p.2) ⬝ᵥ
        fun p => A.vec j.1 p.1 * B.vec j.2 p.2) =
        (star (A.vec i.1) ⬝ᵥ A.vec j.1) * (star (B.vec i.2) ⬝ᵥ B.vec j.2) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [he,A.orth,B.orth]
    by_cases hi : i.1 = j.1 <;> by_cases hj : i.2 = j.2 <;> simp [Prod.ext_iff,hi,hj]

private def reindexFrame (A : Frame X I) (e : J ↪ I) : Frame X J where
  vec j := A.vec (e j)
  orth i j := by simp only [A.orth,e.injective.eq_iff]

private def combineFrame {J : I → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (F : Frame X (Σ i, J i)) (r : ∀ i, Amplitudes (J i)) : Frame X I where
  vec i := ∑ j, (r i).coeff j • F.vec ⟨i,j⟩
  orth i j := by
    simp only [star_sum, star_smul, Amplitudes.coeff_star, sum_dotProduct, dotProduct_sum,
      smul_dotProduct, dotProduct_smul, F.orth, smul_eq_mul]
    by_cases he : i = j
    · subst j
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, ite_true, mul_ite, mul_zero, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ]
      simpa only [Amplitudes.mass,pow_two] using (r i).total
    · simp [Sigma.mk.injEq, he]

variable [Fintype I] (F : Frame X I)

private theorem diagonal_gap_eq (w : I → ℂ) (d : ℂ) :
    F.diagonal w * F.diagonal w - d • F.diagonal w =
      F.diagonal (fun i => w i * w i - d * w i) := by
  rw [F.diagonal_product]
  simp only [Frame.diagonal, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]

private theorem diagonal_bound (w : I → ℂ) {d : ℂ} {i : I} (hi : 0 < w i)
    (h : d • F.diagonal w ≤ F.diagonal w * F.diagonal w) : d ≤ w i := by
  have hp := (sub_nonneg.mpr h).posSemidef
  rw [F.diagonal_gap_eq] at hp
  have hentry (v : I → ℂ) : star (F.vec i) ⬝ᵥ (F.diagonal v *ᵥ F.vec i) = v i := by
    simp [Frame.diagonal, Matrix.sum_mulVec, Matrix.smul_mulVec, Frame.unit,
      Matrix.vecMulVec_mulVec, F.orth, smul_ite, dotProduct_smul]
  have hvalue := hp.dotProduct_mulVec_nonneg (F.vec i)
  rw [hentry] at hvalue
  exact le_of_mul_le_mul_right (sub_nonneg.mp hvalue) hi

end Frame

namespace Blocks

variable {X Y : Type} [Fintype X] [Fintype Y] (M : Blocks X Y)

private def jointEmbedding : (Σ s : M.BC, M.A s.1) ↪ M.AB × M.AC where
  toFun s := (⟨s.1.1,s.2,s.1.2.1⟩,⟨s.1.1,s.2,s.1.2.2⟩)
  inj' := by
    rintro ⟨⟨i,b,c⟩,a⟩ ⟨⟨j,b',c'⟩,a'⟩ h
    have e : i = j := congrArg (fun p : M.AB × M.AC => p.1.1) h
    subst j
    have e₁ : (a,b) = (a',b') := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
    have e₂ : (a,c) = (a',c') := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
    cases e₁
    cases e₂
    rfl

private def jointFrame : Frame (X × Y) M.BC :=
  ((M.L.tensorFrame M.R).reindexFrame M.jointEmbedding).combineFrame (fun s => M.eta s.1)

private def jointWeight (s : M.BC) : ℂ :=
  M.p.mass s.1 * (M.beta s.1).mass s.2.1 * (M.theta s.1).mass s.2.2

private theorem rho_diagonal : M.rho = M.jointFrame.diagonal M.jointWeight := by
  let z (s : M.BC) := M.p.coeff s.1 * (M.beta s.1).coeff s.2.1 * (M.theta s.1).coeff s.2.2
  have hk (s : M.BC) (x : X × Y) : M.kraus s x.1 x.2 = z s * M.jointFrame.vec s x := by
    simp only [kraus, Matrix.of_apply, z, jointFrame, Frame.combineFrame, Frame.reindexFrame,
      Frame.tensorFrame, jointEmbedding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    rfl
  ext x y
  simp only [rho, choi, Matrix.of_apply, Frame.diagonal, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Frame.unit_apply, hk, star_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [z, jointWeight, Amplitudes.mass, star_mul, Amplitudes.coeff_star, pow_two]
  ring

/-- A gap bound `d • R ≤ R²` bounds all positive eigenvalues of `R` below by `d`.
For matched states the two marginal gap bounds multiply. -/
theorem square_gap {d e : ℂ} (he : 0 ≤ e)
    (hL : d • left M.rho ≤ left M.rho * left M.rho)
    (hR : e • right M.rho ≤ right M.rho * right M.rho) :
    (d * e) • M.rho ≤ M.rho * M.rho := by
  rw [M.left_rho] at hL
  rw [M.right_rho] at hR
  refine sub_nonneg.mp ?_
  rw [M.rho_diagonal, Frame.diagonal_gap_eq]
  apply Frame.diagonal_nonneg
  intro s
  have h₀ := mass_nonneg M.p s.1
  have h₁ := mass_nonneg (M.beta s.1) s.2.1
  have h₂ := mass_nonneg (M.theta s.1) s.2.2
  have hw : 0 ≤ M.jointWeight s := mul_nonneg (mul_nonneg h₀ h₁) h₂
  obtain ⟨a⟩ : Nonempty (M.A s.1) := by
    by_contra! h
    have : IsEmpty (M.A s.1) := h
    have ez := (M.eta s.1).total
    simp at ez
  have ha := mass_nonneg (M.eta s.1) a
  have hpa : 0 < M.p.mass s.1 * (M.eta s.1).mass a :=
    mul_pos (lt_of_le_of_ne h₀ (M.p.mass_ne_zero _).symm)
      (lt_of_le_of_ne ha ((M.eta s.1).mass_ne_zero _).symm)
  have lpos : 0 < M.leftWeight ⟨s.1,a,s.2.1⟩ :=
    mul_pos hpa (lt_of_le_of_ne h₁ ((M.beta s.1).mass_ne_zero _).symm)
  have rpos : 0 < M.rightWeight ⟨s.1,a,s.2.2⟩ :=
    mul_pos hpa (lt_of_le_of_ne h₂ ((M.theta s.1).mass_ne_zero _).symm)
  have hl := M.L.diagonal_bound M.leftWeight lpos hL
  have hr := M.R.diagonal_bound M.rightWeight rpos hR
  have hb : M.p.mass s.1 * (M.eta s.1).mass a ^ 2 ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (mass_le_one M.p s.1)
      (pow_le_one₀ ha (mass_le_one (M.eta s.1) a) (n := 2)) (pow_nonneg ha 2) zero_le_one
  have hm : d * e ≤ M.jointWeight s := calc
    _ ≤ M.leftWeight ⟨s.1,a,s.2.1⟩ * M.rightWeight ⟨s.1,a,s.2.2⟩ :=
      mul_le_mul hl hr he lpos.le
    _ = M.jointWeight s * (M.p.mass s.1 * (M.eta s.1).mass a ^ 2) := by
      simp only [leftWeight,rightWeight,jointWeight]
      ring
    _ ≤ M.jointWeight s := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hw
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hm hw)

end Blocks

theorem Matched.square_gap {X Y : Type} [Fintype X] [Fintype Y] {R : Op (X × Y)}
    (h : Matched R) {d e : ℂ} (he : 0 ≤ e)
    (hleft : d • left R ≤ left R * left R) (hright : e • right R ≤ right R * right R) :
    (d * e) • R ≤ R * R := by
  obtain ⟨M,rfl⟩ := h
  exact M.square_gap he hleft hright

end Holant.Channel
