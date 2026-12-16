import Holant.MatchedMarginal
import Holant.ChannelIsometry

/-!
# The Kraus channel of a matched state

The shared matrix units are embedded by summing over a spectator basis.
The reverse representation swaps the two sides and conjugates both frames.
This incorporates the transpose of the source marginal into the notation.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

namespace Frame
variable {I : Type} [DecidableEq I] (F : Frame X I)

def bar : Frame X I where
  vec i := star (F.vec i)
  orth i j := by
    rw [star_star, dotProduct_comm, F.orth]
    simp only [eq_comm (a := j) (b := i)]

@[simp] theorem bar_bar : F.bar.bar = F := by
  cases F
  simp [bar]

theorem bar_unit (i j : I) : F.bar.unit i j = (F.unit j i)ᵀ := by
  ext x y
  simp [bar, unit_apply, mul_comm]

theorem unit_nonneg (i : I) : 0 ≤ F.unit i i :=
  (Matrix.posSemidef_vecMulVec_self_star (F.vec i)).nonneg

variable [Fintype I]

theorem diagonal_nonneg (w : I → ℂ) (hw : ∀ i, 0 ≤ w i) : 0 ≤ F.diagonal w :=
  (Matrix.posSemidef_sum _ fun i _ => (F.unit_nonneg i).posSemidef.smul (hw i)).nonneg

theorem diagonal_product (v w : I → ℂ) :
    F.diagonal v * F.diagonal w = F.diagonal (fun i => v i * w i) := by
  unfold diagonal
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.smul_mul, show (∑ j, w j • F.unit j j) = F.diagonal w from rfl,
    F.mul_diagonal, smul_smul]

theorem diagonal_root [DecidableEq X] (w : I → ℂ) (hw : ∀ i, 0 ≤ w i) :
    root (F.diagonal (fun i => w i ^ 2)) = F.diagonal w := by
  apply (CFC.sqrt_eq_iff _ _ (F.diagonal_nonneg _ (fun i => pow_nonneg (hw i) 2))
    (F.diagonal_nonneg _ hw)).mpr
  rw [F.diagonal_product]
  simp only [sq]

end Frame

omit [Fintype X] in
theorem contraction_tensor (A : Op X) (B C : Op Y) :
    contraction (A ⊗ₖ B) C = trace (Bᵀ * C) • A := by
  ext x y
  simp only [contraction, Matrix.of_apply, Matrix.kronecker_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

omit [Fintype X] in
theorem contraction_smul (z : ℂ) (R : Op (X × Y)) (B : Op Y) :
    contraction (z • R) B = z • contraction R B := by
  ext i j
  simp only [contraction, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [Fintype X] in
theorem contraction_sum (R : K → Op (X × Y)) (B : Op Y) :
    contraction (∑ k, R k) B = ∑ k, contraction (R k) B := by
  ext i j
  simp only [contraction, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k b => ∑ a, R k (i,a) (j,b) * B a b)]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.sum_comm]

namespace Blocks
variable (M : Blocks X Y)

/-- The reverse state has the opposite order of the two bundles, both
expressed in the conjugate frames. -/
abbrev reverse : Blocks Y X where
  n := M.n
  a := M.a
  b := M.c
  c := M.b
  p := M.p
  eta := M.eta
  beta := M.theta
  theta := M.beta
  L := M.R.bar
  R := M.L.bar

@[simp] theorem reverse_reverse : M.reverse.reverse = M := by
  cases M
  simp [reverse, Frame.bar_bar]

theorem kraus_reverse (i : Fin M.n) (b : M.B i) (c : M.C i) :
    M.reverse.kraus ⟨i,c,b⟩ = (M.kraus ⟨i,b,c⟩)ᴴ := by
  ext x y
  simp only [kraus, Matrix.conjTranspose_apply, Matrix.of_apply, reverse,
    Frame.bar, Pi.star_apply, star_sum, star_mul, Amplitudes.coeff_star]
  refine Finset.sum_congr rfl ?_
  intro a _
  ring!

theorem applyK_reverse (A : Op X) :
    applyK M.reverse.kraus A = applyK (adj M.kraus) A := by
  simp only [applyK, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro c _
  exact congrArg (fun W : Matrix Y X ℂ => W * A * Wᴴ) (M.kraus_reverse i b c)

/-- The shared matrix unit on one block, tensored with the spectator identity. -/
def shared (i : Fin M.n) (a d : M.A i) : Op X :=
  ∑ b : M.B i, M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩

def read (D : Op Y) (i : Fin M.n) (a d : M.A i) : ℂ :=
  ∑ c : M.C i, (M.theta i).mass c * trace (M.R.bar.unit ⟨i,d,c⟩ ⟨i,a,c⟩ * D)

def amplitude (s : M.AB) : ℂ :=
  M.p.coeff s.1 * (M.eta s.1).coeff s.2.1 * (M.beta s.1).coeff s.2.2

theorem amplitude_nonneg (s : M.AB) : 0 ≤ M.amplitude s := by
  have h {I : Type} [Fintype I] (r : Amplitudes I) (i : I) : 0 ≤ r.coeff i :=
    Complex.nonneg_iff.mpr ⟨(r.positive i).le, rfl⟩
  exact mul_nonneg (mul_nonneg (h _ _) (h _ _)) (h _ _)

theorem amplitude_sq (s : M.AB) : M.amplitude s ^ 2 = M.leftWeight s := by
  simp only [leftWeight, amplitude, Amplitudes.mass, mul_pow]

variable [DecidableEq X] [DecidableEq Y]

theorem phi_reverse (A : Op X) :
    phi M.reverse.kraus A = phi (adj M.kraus) A := by
  simp only [phi_eq, sigma, M.applyK_reverse]

omit [DecidableEq X] in
theorem sigma_eq : sigma M.kraus = M.L.diagonal M.leftWeight := by
  rw [sigma, ← left_choi]
  exact M.left_rho

theorem root_sigma : root (sigma M.kraus) = M.L.diagonal M.amplitude := by
  rw [M.sigma_eq, ← M.L.diagonal_root M.amplitude M.amplitude_nonneg]
  simp only [M.amplitude_sq]

theorem gamma_unit (s t : M.AB) :
    gamma (sigma M.kraus) (M.L.unit s t) =
      (M.amplitude s * M.amplitude t) • M.L.unit s t := by
  rw [gamma, M.root_sigma, Frame.diagonal_mul, Matrix.smul_mul, Frame.mul_diagonal, smul_smul]

omit [DecidableEq X] [DecidableEq Y] in
private theorem expansion_shared : M.rho =
    ∑ i, ∑ a : M.A i, ∑ d : M.A i, ∑ b : M.B i, ∑ c : M.C i,
      M.wt i b c a d • M.pair i b c a d := by
  rw [M.expansion]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (p : M.B i × M.C i) (q : M.A i × M.A i) =>
      M.wt i p.1 p.2 q.1 q.2 • M.pair i p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using h

private theorem block_formula (D : Op Y) (i : Fin M.n) (a d : M.A i) (b : M.B i) :
    (∑ c : M.C i, contraction (M.wt i b c a d • M.pair i b c a d) D) =
      M.read D i a d • gamma (sigma M.kraus) (M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩) := by
  rw [read, M.gamma_unit, Finset.sum_smul]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [contraction_smul, pair, contraction_tensor, ← Frame.bar_unit, smul_smul, smul_smul]
  apply congrArg (· • M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩)
  simp only [wt, amplitude, Amplitudes.mass]
  ring

/-- Formula for the original contraction in spectral coordinates. -/
theorem original_formula (D : Op Y) :
    applyK M.kraus D = gamma (sigma M.kraus)
      (∑ i, ∑ a : M.A i, ∑ d : M.A i, M.read D i a d • M.shared i a d) := by
  rw [← contraction_choi, show choi M.kraus = M.rho from rfl, M.expansion_shared]
  simp only [contraction_sum, M.block_formula]
  simp only [shared, gamma, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum]

theorem phi_formula (h : Supported M.kraus) (D : Op Y) :
    phi M.kraus D = ∑ i, ∑ a : M.A i, ∑ d : M.A i, M.read D i a d • M.shared i a d := by
  rw [phi_eq, M.original_formula, invGamma_gamma h.target]

end Blocks

end Holant.Channel
