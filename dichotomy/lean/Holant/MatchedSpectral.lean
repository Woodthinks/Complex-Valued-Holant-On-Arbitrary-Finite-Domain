import Holant.ChannelTransport
import Holant.MatchedProjection

/-!
# Normalized spectral frames on the multiplicity spaces

A faithful density compressed to a primitive projection gives a normalized
spectator. Removing zero eigenvalues produces an orthonormal frame whose
support projection is exactly the primitive projection.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Gauge Corners

namespace Amplitudes

variable {I : Type} [Fintype I]

def ofMass (p : I → ℂ) (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) :
    Amplitudes I where
  val i := Real.sqrt (p i).re
  positive i := Real.sqrt_pos.mpr (Complex.pos_iff.mp (hp i)).1
  norm := by
    have he := congrArg Complex.re ht
    have hs (i : I) := Real.sq_sqrt (Complex.pos_iff.mp (hp i)).1.le
    simpa only [Complex.re_sum, Complex.one_re, hs] using he

theorem ofMass_eq (p : I → ℂ) (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) (i : I) :
    (ofMass p hp ht).mass i = p i := sqrt_nonneg_sq (hp i).le

theorem mass_ne_zero (r : Amplitudes I) (i : I) : r.mass i ≠ 0 :=
  pow_ne_zero _ (r.coeff_ne_zero i)

end Amplitudes

namespace Frame
variable [DecidableEq X]

def columns (U : Rot X) : Frame X X where
  vec i x := U x i
  orth i j := congrArg (fun A : Op X => A i j) (rot_left U)

theorem columns_diagonal (U : Rot X) (p : X → ℂ) :
    (columns U).diagonal p = rotateDiagonal U p := by
  ext x y
  rw [rotateDiagonal, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simp only [diagonal, columns, unit_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

def restrict {I : Type} [DecidableEq I] (F : Frame X X) (e : I ↪ X) : Frame X I where
  vec i := F.vec (e i)
  orth i j := by simp only [F.orth, e.injective.eq_iff]

theorem spectral_frame {R : Op X} (hr : R.PosSemidef) (ht : trace R = 1) :
    ∃ (n : ℕ) (F : Frame X (Fin n)) (p : Amplitudes (Fin n)), F.diagonal p.mass = R := by
  classical
  let U := hr.isHermitian.eigenvectorUnitary
  let w : X → ℂ := fun i => hr.isHermitian.eigenvalues i
  let F := columns U
  have hw : ∀ i, 0 ≤ w i := fun i => Complex.nonneg_iff.mpr ⟨hr.eigenvalues_nonneg i,rfl⟩
  have he : F.diagonal w = R := (columns_diagonal U w).trans hr.isHermitian.spectral_theorem.symm
  let J := {i // w i ≠ 0}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let f : Fin (Fintype.card J) ↪ X := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G := F.restrict f
  let p := w ∘ f
  have hp (i : Fin (Fintype.card J)) : 0 < p i :=
    lt_of_le_of_ne (hw _) (Ne.symm (e i).property)
  have hdiag : G.diagonal p = R := by
    rw [← he]
    change (∑ i, w (e i).val • F.unit (e i).val (e i).val) = ∑ i, w i • F.unit i i
    rw [Equiv.sum_comp e (fun a : J => w a.val • F.unit a.val a.val)]
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun i => w i ≠ 0)
      (fun i => w i • F.unit i i)
    have hz : (∑ i : {i // ¬w i ≠ 0}, w i.val • F.unit i.val i.val) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [not_not.mp i.property,zero_smul]
    rw [hz, add_zero] at hsum
    exact hsum
  have hpt : ∑ i, p i = 1 := by rw [← G.diagonal_trace p,hdiag,ht]
  refine ⟨_,G,Amplitudes.ofMass p hp hpt,?_⟩
  rw [show (Amplitudes.ofMass p hp hpt).mass = p from funext (Amplitudes.ofMass_eq p hp hpt)]
  exact hdiag

end Frame

namespace Corners

variable [DecidableEq X] {A : SA X} {D Q : Op X}

theorem spectator_positive (hd : D.PosDef) (hq : Atom A Q) : (spectator D Q).PosSemidef := by
  have h := hd.posSemidef.conjTranspose_mul_mul_same Q
  rw [hq.herm] at h
  exact h.smul (inv_nonneg.mpr (weight_pos hd hq).le)

theorem spectator_trace (hd : D.PosDef) (hq : Atom A Q) : trace (spectator D Q) = 1 := by
  rw [spectator, Matrix.trace_smul, Matrix.mul_assoc, Matrix.trace_mul_comm Q, Matrix.mul_assoc,
    hq.idem, smul_eq_mul]
  exact inv_mul_cancel₀ (weight_pos hd hq).ne'

/-- A spectral frame on the entire support of a spectator. -/
structure Fiber (D Q : Op X) where
  dim : ℕ
  basis : Frame X (Fin dim)
  prob : Amplitudes (Fin dim)
  density : basis.diagonal prob.mass = spectator D Q
  support : basis.diagonal 1 = Q

theorem fiber_exists (hd : D.PosDef) (hq : Atom A Q) (hc : D * Q = Q * D) :
    Nonempty (Fiber D Q) := by
  obtain ⟨n,F,p,he⟩ := Frame.spectral_frame (spectator_positive hd hq) (spectator_trace hd hq)
  refine ⟨⟨n,F,p,he,?_⟩⟩
  have hqs : Q * F.diagonal p.mass = F.diagonal p.mass := by
    rw [he, spectator, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq.idem]
  have hden : D * Q = weight D Q • F.diagonal p.mass := by
    rw [he, spectator, smul_inv_smul₀ (weight_pos hd hq).ne', ← hc, Matrix.mul_assoc, hq.idem]
  have hprod : F.diagonal p.mass * F.diagonal (fun i => (p.mass i)⁻¹) = F.diagonal 1 := by
    rw [F.diagonal_product]
    exact congrArg F.diagonal (funext fun i => mul_inv_cancel₀ (p.mass_ne_zero i))
  have hfull : Q * F.diagonal 1 = F.diagonal 1 := by
    rw [← hprod, ← Matrix.mul_assoc, hqs]
  apply hd.isUnit.mul_right_inj.mp
  calc
    _ = D * Q * F.diagonal 1 := by rw [Matrix.mul_assoc,hfull]
    _ = D * Q := by
      rw [hden,Matrix.smul_mul,F.diagonal_product]
      simp only [Pi.one_apply,mul_one]

end Corners
end Holant.Channel