import Holant.ChannelWeighted
import Mathlib.Algebra.Star.Subalgebra

/-!
# Fixed algebras of the channel

A direct sum-of-squares argument proves the multiplicative-domain identity.
The faithful state converts a vanishing expectation into a matrix equality.
Each Kraus intertwining relation can then be read off separately. This also
identifies the two fixed algebras on opposite sides of the cut.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

/-- A faithful state detects every nonzero positive operator. -/
theorem trace_faithful [DecidableEq X] {D A : Op X} (hd : D.PosDef) (ha : A.PosSemidef) :
    trace (D * A) = 0 ↔ A = 0 := by
  have h : (gamma D A).PosSemidef := by
    simpa only [gamma, root_star] using ha.mul_mul_conjTranspose_same (root D)
  rw [← gamma_one hd.posSemidef, ← gamma_slide, Matrix.one_mul,
    h.trace_eq_zero_iff, gamma_eq_zero_iff hd]

theorem gram_sum_zero_iff (W : K → Matrix X Y ℂ) :
    (∑ k, W k * (W k)ᴴ) = 0 ↔ ∀ k, W k = 0 := by
  constructor
  · intro h k
    have e := congrArg Matrix.trace h
    rw [Matrix.trace_sum, Matrix.trace_zero] at e
    have hn (i : K) (_ : i ∈ Finset.univ) : 0 ≤ trace (W i * (W i)ᴴ) :=
      (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg hn).mp e k (Finset.mem_univ _))
  · intro h
    simp [h]

section Schwarz
variable [DecidableEq X] [DecidableEq Y] {W : K → Matrix X Y ℂ}

def residual (W : K → Matrix X Y ℂ) (A : Op Y) (k : K) :=
  applyK W A * W k - W k * A

/-- Exact Kraus expansion of the Schwarz difference. -/
theorem schwarz_sum (hu : applyK W 1 = 1) (A : Op Y) :
    (∑ k, residual W A k * (residual W A k)ᴴ) =
      applyK W (A * Aᴴ) - applyK W A * (applyK W A)ᴴ := by
  let B := applyK W A
  have ht (k : K) :
      residual W A k * (residual W A k)ᴴ =
        (B * (W k * (1 : Op Y) * (W k)ᴴ) * Bᴴ - B * (W k * Aᴴ * (W k)ᴴ)) -
        ((W k * A * (W k)ᴴ) * Bᴴ - W k * (A * Aᴴ) * (W k)ᴴ) := by
    simp only [residual, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [Finset.sum_congr rfl (fun k _ => ht k)]
  simp only [Finset.sum_sub_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum]
  change B * applyK W 1 * Bᴴ - B * applyK W Aᴴ -
    (applyK W A * Bᴴ - applyK W (A * Aᴴ)) = _
  rw [hu, Matrix.mul_one, applyK_star]
  simp only [B, sub_self, zero_sub, neg_sub]

theorem schwarz_pos (hu : applyK W 1 = 1) (A : Op Y) :
    (applyK W (A * Aᴴ) - applyK W A * (applyK W A)ᴴ).PosSemidef := by
  rw [← schwarz_sum hu]
  exact Matrix.posSemidef_sum _ fun _ _ => Matrix.posSemidef_self_mul_conjTranspose _

theorem schwarz_iff (hu : applyK W 1 = 1) (A : Op Y) :
    applyK W (A * Aᴴ) = applyK W A * (applyK W A)ᴴ ↔
      ∀ k, applyK W A * W k = W k * A := by
  rw [← sub_eq_zero, ← schwarz_sum hu, gram_sum_zero_iff]
  simp only [residual, sub_eq_zero]

end Schwarz

section Commutant

variable {V : K → Op X} {D : Op X} [DecidableEq X]

theorem fixed_iff_commute (hu : applyK V 1 = 1)
    (hd : D.PosDef) (hp : ∀ A, trace (D * applyK V A) = trace (D * A)) (A : Op X) :
    applyK V A = A ↔ ∀ k, A * V k = V k * A := by
  constructor
  · intro h
    have he : applyK V (A * Aᴴ) = applyK V A * (applyK V A)ᴴ := by
      rw [← sub_eq_zero, ← trace_faithful hd (schwarz_pos hu A)]
      rw [Matrix.mul_sub, Matrix.trace_sub, hp, h, sub_self]
    simpa only [h] using (schwarz_iff hu A).mp he
  · intro h
    calc
      applyK V A = A * applyK V 1 := by
        simp only [applyK, Matrix.mul_one, Matrix.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [← Matrix.mul_assoc, h]
      _ = A := by rw [hu, Matrix.mul_one]

end Commutant

/-- An intertwiner at each Kraus index gives a left module identity. -/
theorem intertwiner_left {V : K → Matrix X Y ℂ} {A : Op X} {B : Op Y}
    (h : ∀ k, A * V k = V k * B) (D : Op Y) :
    applyK V (B * D) = A * applyK V D := by
  simp only [applyK, Matrix.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← Matrix.mul_assoc, ← h]
  simp only [Matrix.mul_assoc]

section RoundTrip
variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem fixed_iff (h : Supported V) (A : Op X) :
    S V A = A ↔ ∀ k, A * step V k = step V k * A :=
  fixed_iff_commute (S_one h) h.target (S_preserves h) _

theorem fixed_star {A : Op X} (ha : S V A = A) : S V Aᴴ = Aᴴ := by
  unfold S at *
  rw [applyK_star, ha]

theorem S_mul_left (h : Supported V) {A : Op X} (ha : S V A = A) (D : Op X) :
    S V (A * D) = A * S V D :=
  intertwiner_left ((fixed_iff h _).mp ha) D

theorem S_mul_right (h : Supported V) {A : Op X} (ha : S V A = A) (D : Op X) :
    S V (D * A) = S V D * A := by
  have he := congrArg Matrix.conjTranspose (S_mul_left h (fixed_star ha) Dᴴ)
  simpa only [S, ← applyK_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he

/-- The fixed space is a concrete unital star subalgebra of the entire
output matrix algebra. -/
def fixed (h : Supported V) : StarSubalgebra ℂ (Op X) where
  carrier := {A | S V A = A}
  one_mem' := S_one h
  zero_mem' := applyK_zero _
  add_mem' {A B} ha hb := by
    change S V A = A at ha
    change S V B = B at hb
    exact (applyK_add (step V) A B).trans (congrArg₂ (· + ·) ha hb)
  mul_mem' {A B} ha hb := by
    change S V B = B at hb
    exact (S_mul_left h ha B).trans (congrArg (A * ·) hb)
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (applyK_smul (step V) z 1).trans (congrArg (z • ·) (S_one h))
  star_mem' ha := fixed_star ha

theorem mem_fixed (h : Supported V) (A : Op X) : A ∈ fixed h ↔ S V A = A := Iff.rfl

end RoundTrip

end Holant.Channel
