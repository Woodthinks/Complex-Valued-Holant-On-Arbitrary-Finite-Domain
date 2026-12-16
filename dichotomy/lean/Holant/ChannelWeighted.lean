import Holant.Channel

/-!
# Weighted adjoints and the two-bundle channel

All inverses below are taken in supported coordinates. The two positivity
conditions on the marginals state precisely the full-support requirement.
The Kraus family for the reverse direction is the adjoint of the original
family before each side receives its own normalization.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

/-- Kraus composition in the order of function composition. -/
def compose (V : K → Matrix X Y ℂ) (W : L → Matrix Y Z ℂ) :
    K × L → Matrix X Z ℂ := fun k => V k.1 * W k.2

omit [Fintype X] in
theorem applyK_compose (V : K → Matrix X Y ℂ) (W : L → Matrix Y Z ℂ) (B : Op Z) :
    applyK (compose V W) B = applyK V (applyK W B) := by
  simp only [applyK, compose, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

section Weight

variable [DecidableEq X]

def root (D : Op X) : Op X := CFC.sqrt D

theorem root_psd (D : Op X) : (root D).PosSemidef :=
  (CFC.sqrt_nonneg D).posSemidef

@[simp] theorem root_star (D : Op X) : (root D)ᴴ = root D :=
  (root_psd D).isHermitian

theorem root_sq {D : Op X} (h : D.PosSemidef) : root D * root D = D :=
  CFC.sqrt_mul_sqrt_self D h.nonneg

def gamma (D B : Op X) : Op X := root D * B * root D

theorem gamma_star (D B : Op X) : (gamma D B)ᴴ = gamma D Bᴴ := by
  simp only [gamma, Matrix.conjTranspose_mul, root_star, Matrix.mul_assoc]

theorem gamma_slide (D A B : Op X) : trace (A * gamma D B) = trace (gamma D A * B) := by
  unfold gamma
  rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc]

theorem gamma_twice (D B : Op X) : gamma (root D) (gamma (root D) B) = gamma D B := by
  unfold gamma
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (root (root D)) (root (root D)),
    root_sq (root_psd D)]

/-- Weighted Hilbert--Schmidt pairing from the channel criterion. -/
def weighted (D A B : Op X) : ℂ := trace (Aᴴ * gamma D B)

theorem weighted_gram (D A B : Op X) :
    weighted D A B = trace ((gamma (root D) A)ᴴ * gamma (root D) B) := by
  rw [gamma_star, ← gamma_slide, gamma_twice]
  rfl

theorem weighted_nonneg (D A : Op X) : 0 ≤ weighted D A A := by
  rw [weighted_gram]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

theorem weighted_sub_left (D A B C : Op X) :
    weighted D (A-B) C = weighted D A C - weighted D B C := by
  simp only [weighted, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem weighted_sub_right (D A B C : Op X) :
    weighted D C (A-B) = weighted D C A - weighted D C B := by
  simp only [weighted, gamma, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem root_pd {D : Op X} (h : D.PosDef) : (root D).PosDef :=
  (root_psd D).posDef_iff_isUnit.mpr
    ((CFC.isUnit_sqrt_iff D h.posSemidef.nonneg).mpr h.isUnit)

theorem root_det {D : Op X} (h : D.PosDef) : IsUnit (root D).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (root_pd h).isUnit

def invGamma (D A : Op X) : Op X := (root D)⁻¹ * A * (root D)⁻¹

theorem gamma_invGamma {D : Op X} (h : D.PosDef) (A : Op X) :
    gamma D (invGamma D A) = A := by
  unfold gamma invGamma
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (root_det h),
    Matrix.nonsing_inv_mul_cancel_right _ _ (root_det h)]

theorem invGamma_gamma {D : Op X} (h : D.PosDef) (A : Op X) :
    invGamma D (gamma D A) = A := by
  unfold gamma invGamma
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (root_det h),
    Matrix.mul_nonsing_inv_cancel_right _ _ (root_det h)]

theorem gamma_one {D : Op X} (h : D.PosSemidef) : gamma D 1 = D := by
  rw [gamma, Matrix.mul_one, root_sq h]

theorem gamma_eq_zero_iff {D : Op X} (h : D.PosDef) (A : Op X) :
    gamma D A = 0 ↔ A = 0 := by
  constructor
  · intro he
    rw [← invGamma_gamma h A, he]
    simp [invGamma]
  · intro he
    simp [he, gamma]

theorem weighted_eq_zero_iff {D : Op X} (h : D.PosDef) (A : Op X) :
    weighted D A A = 0 ↔ A = 0 := by
  rw [weighted_gram, Matrix.trace_conjTranspose_mul_self_eq_zero_iff,
    gamma_eq_zero_iff (root_pd h)]

theorem weighted_one {D : Op X} (h : D.PosSemidef) (A : Op X) :
    weighted D 1 A = trace (D * A) := by
  rw [weighted, Matrix.conjTranspose_one, gamma_slide, gamma_one h]

end Weight

section Normalization

variable [DecidableEq X] [DecidableEq Y]

/-- The left marginal of the state with Kraus family V. -/
def sigma (V : K → Matrix X Y ℂ) : Op X := applyK V 1

/-- The active coordinates of both bundles have faithful marginals. -/
structure Supported (V : K → Matrix X Y ℂ) : Prop where
  source : (sigma (adj V)).PosDef
  target : (sigma V).PosDef

theorem Supported.adjoint {V : K → Matrix X Y ℂ} (h : Supported V) : Supported (adj V) :=
  ⟨by rw [adj_adj]; exact h.target, h.source⟩

/-- Kraus family of the normalized transfer. -/
def normalized (V : K → Matrix X Y ℂ) : K → Matrix X Y ℂ :=
  fun k => (root (sigma V))⁻¹ * V k

def phi (V : K → Matrix X Y ℂ) := applyK (normalized V)

theorem phi_eq (V : K → Matrix X Y ℂ) (B : Op Y) :
    phi V B = invGamma (sigma V) (applyK V B) := by
  have hh := (root_psd (sigma V)).isHermitian.inv.eq
  simp only [phi, applyK, normalized, invGamma, Matrix.conjTranspose_mul,
    hh, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

variable {V : K → Matrix X Y ℂ}

theorem gamma_phi (h : Supported V) (B : Op Y) : gamma (sigma V) (phi V B) = applyK V B := by
  rw [phi_eq, gamma_invGamma h.target]

theorem phi_one (h : Supported V) : phi V 1 = 1 := by
  rw [phi_eq, show applyK V 1 = sigma V from rfl]
  exact (congrArg (invGamma (sigma V)) (gamma_one h.target.posSemidef).symm).trans
    (invGamma_gamma h.target _)

theorem phi_star (B : Op Y) : phi V Bᴴ = (phi V B)ᴴ := applyK_star _ _

theorem phi_pos {B : Op Y} (hb : B.PosSemidef) : (phi V B).PosSemidef :=
  applyK_pos _ hb

/-- The adjoint for the weighted pairings uses the separately normalized
Kraus family of the reverse map. -/
theorem weighted_adjoint (h : Supported V) (A : Op X) (B : Op Y) :
    weighted (sigma V) A (phi V B) = weighted (sigma (adj V)) (phi (adj V) A) B := by
  rw [weighted, weighted, gamma_phi h, applyK_trace, gamma_slide,
    ← gamma_star, gamma_phi h.adjoint, applyK_star]

theorem state_preserving (h : Supported V) (B : Op Y) :
    trace (sigma V * phi V B) = trace (sigma (adj V) * B) := by
  rw [← weighted_one h.target.posSemidef, weighted_adjoint h, phi_one h.adjoint,
    weighted_one h.source.posSemidef]

def step (V : K → Matrix X Y ℂ) := compose (normalized V) (normalized (adj V))

/-- The round trip S = ΦΨ on the output bundle. -/
def S (V : K → Matrix X Y ℂ) := applyK (step V)

theorem S_eq (V : K → Matrix X Y ℂ) (A : Op X) :
    S V A = phi V (phi (adj V) A) := applyK_compose _ _ _

theorem S_one (h : Supported V) : S V 1 = 1 := by
  rw [S_eq, phi_one h.adjoint, phi_one h]

theorem S_preserves (h : Supported V) (A : Op X) :
    trace (sigma V * S V A) = trace (sigma V * A) := by
  rw [S_eq, state_preserving h, state_preserving h.adjoint, adj_adj]

theorem weighted_S (h : Supported V) (A B : Op X) :
    weighted (sigma V) A (S V B) =
      weighted (sigma (adj V)) (phi (adj V) A) (phi (adj V) B) := by
  rw [S_eq, weighted_adjoint h]

theorem S_selfadjoint (h : Supported V) (A B : Op X) :
    weighted (sigma V) A (S V B) = weighted (sigma V) (S V A) B := by
  rw [weighted_S h, weighted_adjoint h.adjoint, adj_adj, S_eq]

theorem S_nonneg (h : Supported V) (A : Op X) : 0 ≤ weighted (sigma V) A (S V A) := by
  rw [weighted_S h]
  exact weighted_nonneg _ _

end Normalization

end Holant.Channel
