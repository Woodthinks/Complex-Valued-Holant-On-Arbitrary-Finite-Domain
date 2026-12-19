import Holant.ClassicalIncluded

/-!
# A channel test compatible with sector weights

Normalized round trips on the original supports test matching.
A common positive scalar in a channel cancels against its two
marginal normalizers. The intertwining identity is valid at zero
eigenvalues, with supported spectral powers throughout.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Gauge Corners

variable {X Y Z K : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem criterion (V : K → Matrix X Y ℂ) (ht : trace (choi V) = 1) :
    Matched (choi V) ↔ ∀ A, ambientS V (ambientS V A) = ambientS V A := by
  obtain ⟨m,n,U,W,T,c⟩ := compression_exists V ht
  rw [c.criterion ht]
  constructor
  · intro h D
    rw [c.round_trip,c.round_trip,expand_pull c.first,h _]
  intro h D
  have he := h (expand U D)
  rw [c.round_trip,c.round_trip,expand_pull c.first,expand_pull c.first] at he
  have hx := congrArg (expand Uᴴ) he
  rwa [expand_pull c.first,expand_pull c.first] at hx

theorem diagonal_scalar (u : Rot Z) (q : Z → ℂ) (c : ℂ) :
    rotateDiagonal u (fun z => c * q z) = c • rotateDiagonal u q := by
  have he : Matrix.diagonal (fun z => c * q z) = c • Matrix.diagonal q := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [rotateDiagonal,he,map_smul]
  rfl

theorem scaled_intertwine {M : Op X} {D : Op Z} {A : Matrix X Z ℂ}
    (hm : M.PosSemidef) (hd : D.PosSemidef) (c : ℂ)
    (ha : M * A = A * (c • D)) (t : ℝ) :
    powerAt hm t * A = A * ((powerSpecialization t c) • powerAt hd t) := by
  let p : X → ℂ := fun i => hm.isHermitian.eigenvalues i
  let q : Z → ℂ := fun i => hd.isHermitian.eigenvalues i
  let U := hm.isHermitian.eigenvectorUnitary
  let W := hd.isHermitian.eigenvectorUnitary
  have h1 : rotateDiagonal U p = M := hm.isHermitian.spectral_theorem.symm
  have h2 : rotateDiagonal W q = D := hd.isHermitian.spectral_theorem.symm
  have he := rotated_intertwine U W p (fun z => c * q z) (powerSpecialization t)
    (A := A) (by rw [h1,diagonal_scalar,h2,ha])
  have hx : powerSpecialization t ∘ p = fun i =>
      if hm.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (hm.isHermitian.eigenvalues i ^ t : ℝ) :=
    funext fun i => powerSpecialization_real t (hm.eigenvalues_nonneg i)
  have hz : powerSpecialization t ∘ (fun z => c * q z) = fun i => powerSpecialization t c *
      if hd.isHermitian.eigenvalues i = 0 then (0 : ℂ)
      else (hd.isHermitian.eigenvalues i ^ t : ℝ) :=
    funext fun i => (map_mul _ _ _).trans
      (congrArg (powerSpecialization t c * ·) (powerSpecialization_real t (hd.eigenvalues_nonneg i)))
  rw [hx,hz,diagonal_scalar] at he
  exact he

theorem cancel (c : ℝ) (hc : 0 < c) :
    (c : ℂ) * powerSpecialization (-(1/2)) (c : ℂ) *
      powerSpecialization (-(1/2)) (c : ℂ) = 1 := by
  rw [powerSpecialization_real _ hc.le,ite_eq_right hc.ne',mul_assoc,← Complex.ofReal_mul,
    ← Real.rpow_add hc,show -(1/2 : ℝ) + -(1/2) = -1 by norm_num,
    Real.rpow_neg_one,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

end Conditional

end Holant.Pauli

