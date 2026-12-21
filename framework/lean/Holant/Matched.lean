import Holant.Channel

/-!
# Matched states in spectral coordinates

Orthogonal frames place the shared and spectator eigenspaces inside the
ambient bundles. The frames may be incomplete, so the description includes
proper support subspaces. Each block has a shared Schmidt vector and two
independent spectator densities.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y I : Type}

/-- Positive amplitudes, whose squares form a probability distribution. -/
structure Amplitudes (I : Type) [Fintype I] where
  val : I → ℝ
  positive : ∀ i, 0 < val i
  norm : ∑ i, (val i) ^ 2 = 1

namespace Amplitudes
variable [Fintype I] (r : Amplitudes I)

def coeff (i : I) : ℂ := r.val i
def mass (i : I) : ℂ := r.coeff i ^ 2

@[simp] theorem coeff_star (i : I) : star (r.coeff i) = r.coeff i := by
  simp [coeff]

@[simp] theorem total : ∑ i, r.mass i = 1 := by
  have h := congrArg Complex.ofRealHom r.norm
  change (∑ i, Complex.ofRealHom (r.val i) ^ 2) = 1
  simpa only [map_sum, map_pow, map_one] using h

theorem coeff_ne_zero (i : I) : r.coeff i ≠ 0 := by
  simp [coeff, (r.positive i).ne']

end Amplitudes

/-- Column vectors in an arbitrary orthonormal frame. -/
structure Frame (X I : Type) [Fintype X] [DecidableEq I] where
  vec : I → X → ℂ
  orth : ∀ i j, star (vec i) ⬝ᵥ vec j = if i = j then 1 else 0

namespace Frame
variable [Fintype X] [DecidableEq I] (F : Frame X I)

def unit (i j : I) : Op X := vecMulVec (F.vec i) (star (F.vec j))

theorem unit_apply (i j : I) (x y : X) :
    F.unit i j x y = F.vec i x * star (F.vec j y) := rfl

theorem unit_star (i j : I) : (F.unit i j)ᴴ = F.unit j i := by
  simp only [unit, Matrix.conjTranspose_vecMulVec, star_star]

theorem unit_trace (i j : I) : trace (F.unit i j) = if i = j then 1 else 0 := by
  rw [unit, Matrix.trace_vecMulVec, dotProduct_comm, F.orth]
  simp only [eq_comm (a := i) (b := j)]

theorem unit_mul (i j k l : I) :
    F.unit i j * F.unit k l = if j = k then F.unit i l else 0 := by
  simp only [unit, Matrix.vecMulVec_mul_vecMulVec, F.orth]
  split <;> simp

variable [Fintype I]

def diagonal (w : I → ℂ) : Op X := ∑ i, w i • F.unit i i

theorem diagonal_mul (w : I → ℂ) (i j : I) :
    F.diagonal w * F.unit i j = w i • F.unit i j := by
  simp [diagonal, Matrix.sum_mul, Matrix.smul_mul, unit_mul, smul_ite]

theorem mul_diagonal (w : I → ℂ) (i j : I) :
    F.unit i j * F.diagonal w = w j • F.unit i j := by
  simp [diagonal, Matrix.mul_sum, Matrix.mul_smul, unit_mul, smul_ite]

theorem diagonal_trace (w : I → ℂ) : trace (F.diagonal w) = ∑ i, w i := by
  simp [diagonal, Matrix.trace_sum, Matrix.trace_smul, unit_trace]

end Frame

variable [Fintype X] [Fintype Y]

/-- Shared label i, shared quantum index a, and local spectator indices b,c.
The frame vectors on the second bundle use the unconjugated coordinates
of the state, before the transpose in the reverse channel. -/
structure Blocks (X Y : Type) [Fintype X] [Fintype Y] where
  n : ℕ
  a : Fin n → ℕ
  b : Fin n → ℕ
  c : Fin n → ℕ
  p : Amplitudes (Fin n)
  eta : ∀ i, Amplitudes (Fin (a i))
  beta : ∀ i, Amplitudes (Fin (b i))
  theta : ∀ i, Amplitudes (Fin (c i))
  L : Frame X (Σ i, Fin (a i) × Fin (b i))
  R : Frame Y (Σ i, Fin (a i) × Fin (c i))

namespace Blocks

variable (M : Blocks X Y)

abbrev A (i : Fin M.n) := Fin (M.a i)
abbrev B (i : Fin M.n) := Fin (M.b i)
abbrev C (i : Fin M.n) := Fin (M.c i)
abbrev AB := Σ i, M.A i × M.B i
abbrev AC := Σ i, M.A i × M.C i
abbrev BC := Σ i, M.B i × M.C i

/-- One Kraus matrix per classical label and pair of spectator indices.
Each column of the Choi factor is the corresponding shared pure vector. -/
def kraus (s : M.BC) : Matrix X Y ℂ :=
  Matrix.of fun x y => ∑ a : M.A s.1,
    M.p.coeff s.1 * (M.beta s.1).coeff s.2.1 * (M.theta s.1).coeff s.2.2 *
      (M.eta s.1).coeff a * M.L.vec ⟨s.1,a,s.2.1⟩ x * M.R.vec ⟨s.1,a,s.2.2⟩ y

def rho : Op (X × Y) := choi M.kraus

theorem rho_pos : M.rho.PosSemidef := choi_pos M.kraus

def pair (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) : Op (X × Y) :=
  M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ ⊗ₖ M.R.unit ⟨i,a,c⟩ ⟨i,d,c⟩

def wt (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) : ℂ :=
  M.p.mass i * (M.beta i).mass b * (M.theta i).mass c *
    (M.eta i).coeff a * (M.eta i).coeff d

/-- Expansion of the matched density in matrix units on each support. -/
theorem expansion :
    M.rho = ∑ i, ∑ b : M.B i, ∑ c : M.C i, ∑ a : M.A i, ∑ d : M.A i,
      M.wt i b c a d • M.pair i b c a d := by
  ext ⟨x,y⟩ ⟨v,w⟩
  simp only [rho, choi, Matrix.of_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
    kraus, star_sum, Finset.sum_mul_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro b _
  refine Finset.sum_congr rfl ?_
  intro c _
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [wt, Amplitudes.mass, pair, Matrix.kronecker_apply, Frame.unit_apply,
    star_mul, Amplitudes.coeff_star]
  ring

def leftWeight (s : M.AB) : ℂ :=
  M.p.mass s.1 * (M.eta s.1).mass s.2.1 * (M.beta s.1).mass s.2.2

def rightWeight (s : M.AC) : ℂ :=
  M.p.mass s.1 * (M.eta s.1).mass s.2.1 * (M.theta s.1).mass s.2.2

end Blocks

/-- The matched form, with a basis allowed to vary on either side. -/
def Matched (R : Op (X × Y)) : Prop := ∃ M : Blocks X Y, M.rho = R

end Holant.Channel
