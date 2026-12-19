import Holant.ClassicalNormalize

/-!
# Conditioning the normalized channel

A control projection may have arbitrary nonzero multiplicity. Restricting
each column of the projection intertwines the two supported normalizers.
After summing the two-sided contraction the multiplicity cancels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {A B X Y K L : Type}
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype K] [Fintype L]
  [DecidableEq A] [DecidableEq B] [DecidableEq X] [DecidableEq Y]
  {E : Op A} {F : Op B}
  {V : K → Matrix (A × X) (B × Y) ℂ} {W : L → Matrix X Y ℂ}

def leg (E : Op A) (X : Type) [DecidableEq X] (b : A) : Matrix (A × X) X ℂ :=
  Matrix.of fun p i => E p.1 b * (1 : Op X) p.2 i

omit [Fintype A] [DecidableEq A] in
theorem leg_product (E : Op A) (b : A) (D : Op X) (p : A × X) (i : X) :
    (leg E X b * D) p i = (E ⊗ₖ D) p (b,i) := by
  simp [leg,Matrix.mul_apply,Matrix.one_apply]

omit [DecidableEq A] in
theorem leg_restrict (E : Op A) (b : A) (M : Op (A × X)) (p : A × X) (i : X) :
    (M * leg E X b) p i = (M * (E ⊗ₖ (1 : Op X))) p (b,i) := rfl

theorem functional {M : Op (A × X)} {D : Op X}
    (hm : M.PosSemidef) (hd : D.PosSemidef) (c : ℂ)
    (h : M * (E ⊗ₖ (1 : Op X)) = E ⊗ₖ (c • D)) (t : ℝ) :
    powerAt hm t * (E ⊗ₖ (1 : Op X)) = E ⊗ₖ (powerSpecialization t c • powerAt hd t) := by
  have hl (b : A) : M * leg E X b = leg E X b * (c • D) := by
    ext p i
    rw [leg_restrict,leg_product,h]
  ext p ⟨b,i⟩
  rw [← leg_restrict,scaled_intertwine hm hd c (hl b),leg_product]

theorem normalize_block {c : ℝ} (hc : 0 < c)
    (he : Eᴴ = E) (hi : E * E = E)
    (hm : sigma V * (E ⊗ₖ (1 : Op X)) = E ⊗ₖ ((c : ℂ) • sigma W))
    (h : ∀ D, applyK V (F ⊗ₖ D) = E ⊗ₖ ((c : ℂ) • applyK W D)) (D : Op Y) :
    ambientPhi V (F ⊗ₖ D) = E ⊗ₖ ambientPhi W D := by
  let a := powerSpecialization (-(1/2)) (c : ℂ)
  let H := E ⊗ₖ (1 : Op X)
  have hn : normalizer V * H = E ⊗ₖ (a • normalizer W) :=
    functional (sigma_pos V) (sigma_pos W) _ hm _
  have ha : star a = a := by
    simp only [a,powerSpecialization_real _ hc.le,ite_eq_right hc.ne',Complex.star_def,
      Complex.conj_ofReal]
  have hr : H * normalizer V = E ⊗ₖ (a • normalizer W) := by
    have hh := congrArg Matrix.conjTranspose hn
    have ht : Hᴴ = H := by
      unfold H
      rw [Matrix.conjTranspose_kronecker,he,Matrix.conjTranspose_one]
    rwa [Matrix.conjTranspose_mul,ht,normalizer_star,Matrix.conjTranspose_kronecker,
      he,Matrix.conjTranspose_smul,ha,normalizer_star] at hh
  have hk : applyK V (F ⊗ₖ D) = H * (E ⊗ₖ ((c : ℂ) • applyK W D)) * H := by
    unfold H
    rw [h,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hi,hi,Matrix.one_mul,Matrix.mul_one]
  rw [ambientPhi,hk,← Matrix.mul_assoc,← Matrix.mul_assoc,hn,Matrix.mul_assoc _ H,hr,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,hi,hi]
  have hca : a * (c : ℂ) * a = 1 := by
    rw [mul_comm a (c : ℂ)]
    exact cancel c hc
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_assoc,hca,one_smul, ambientPhi]

end Conditional

end Holant.Pauli

