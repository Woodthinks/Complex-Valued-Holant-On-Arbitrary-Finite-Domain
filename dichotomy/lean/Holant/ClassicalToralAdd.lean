import Holant.ClassicalToralChart

/-!
# Additive restriction of the torus

Each direction restricts to a scalar and one function of each position.
The decomposition holds in the single product basis chosen using the
separating direction. It applies to both positive and unitary actions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge Change Mixing
open scoped Classical MatrixOrder ComplexOrder

variable {I X K : Type} [Fintype X] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  {T : I → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  {U : Matrix X K ℂ} {V : Matrix X (Config T) ℂ} {F : ∀ i, Rot (T i)}
  {L : Submodule ℝ (K → ℝ)} {t : Config T → K}

theorem Fits.action (h : Fits U V F L t) (hs : U * Uᴴ * V = V)
    {p : K → ℝ} (hp : p ∈ L) (f : ℝ → ℂ) :
    Channel.expand U (Matrix.diagonal (f ∘ p)) * columns V F =
      columns V F * Matrix.diagonal (f ∘ p ∘ t) := by
  have e : Matrix.diagonal (f ∘ p) * view U V F =
      view U V F * Matrix.diagonal (f ∘ p ∘ t) := by
    ext x a
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,Function.comp_apply,
      Function.comp_apply,Function.comp_apply]
    by_cases w : view U V F x a = 0
    · rw [w,mul_zero,zero_mul]
    rw [h.reads x a w p hp,mul_comm]
  have r : U * view U V F = columns V F := by
    rw [view,columns,← Matrix.mul_assoc,← Matrix.mul_assoc,hs]
  rw [Channel.expand,Matrix.mul_assoc,Matrix.mul_assoc,
    show Uᴴ * columns V F = view U V F from rfl,e,← Matrix.mul_assoc,r]

omit [Fintype X] [DecidableEq K] in
theorem pos_log {x : ℂ} (hx : 0 < x) : (Real.exp (Real.log x.re) : ℂ) = x := by
  obtain ⟨a,b⟩ := Complex.pos_iff.mp hx
  rw [Real.exp_log a]
  exact Complex.ext rfl b

theorem Fits.compressed (h : Fits U V F L t) (hv : Vᴴ * V = 1)
    (hs : U * Uᴴ * V = V) {p : K → ℝ} (hp : p ∈ L)
    {z : ℂ} {A : ∀ i, Op (T i)} (e : tilt U p * V = V * (z • kron A)) :
    Matrix.diagonal (fun a => (Real.exp (p (t a)) : ℂ)) =
      z • kron (fun i => (F i).valᴴ * A i * (F i).val) := by
  have w : tilt U p * columns V F =
      columns V F * Matrix.diagonal (fun a => (Real.exp (p (t a)) : ℂ)) :=
    h.action hs hp (fun r => (Real.exp r : ℂ))
  have q := congrArg (fun R => (columns V F)ᴴ * R) w.symm
  rw [← Matrix.mul_assoc,column_iso _ _ hv,one_mul,columns,← Matrix.mul_assoc (tilt U p),
    e,Matrix.conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at q
  rw [Matrix.mul_assoc _ Vᴴ V,hv,mul_one,Matrix.mul_smul,Matrix.smul_mul,
    kron_star,kron_mul,kron_mul] at q
  exact q

theorem Fits.additive (h : Fits U V F L t) (g : Products U V L) (hv : Vᴴ * V = 1)
    (hs : U * Uᴴ * V = V) {p : K → ℝ} (hp : p ∈ L) :
    ∃ (z : ℝ) (y : ∀ i, T i → ℝ), ∀ a, p (t a) = z + ∑ i, y i (a i) := by
  obtain ⟨z,A,hz,ha,e⟩ := g p hp
  let B := fun i => (F i).valᴴ * A i * (F i).val
  have hb (i : I) : (B i).PosDef := by
    apply (ha i).conjTranspose_mul_mul_same
    intro a b u
    have q := congrArg (F i).valᴴ.mulVec u
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,rot_left,Matrix.one_mulVec,Matrix.one_mulVec] at q
  have u : Matrix.diagonal (fun a => (Real.exp (p (t a)) : ℂ)) = z • kron B :=
    h.compressed hv hs hp e
  refine ⟨Real.log z.re,fun i x => Real.log ((B i) x x).re,fun a => ?_⟩
  apply Real.exp_injective
  apply Complex.ofReal_injective
  rw [Real.exp_add,Real.exp_sum,Complex.ofReal_mul,Complex.ofReal_prod,pos_log hz]
  have hs : ∀ i, (Real.exp (Real.log ((B i) (a i) (a i)).re) : ℂ) = (B i) (a i) (a i) :=
    fun i => pos_log (hb i).diag_pos
  simp only [hs]
  have r := congrArg (fun M => M a a) u
  rw [Matrix.diagonal_apply_eq] at r
  exact r

end Slot.Toral

end Holant.Pauli

