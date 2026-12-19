import Holant.ClassicalToralSeparate
import Holant.ClassicalKron

/-!
# Simultaneous product coordinates for a physical sector

Once every exponential acts by a product in the sector, the factors for
one separating exponential determine a product basis for all toral
directions. No choices need to agree between different factorizations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge Change Mixing
open scoped Classical MatrixOrder ComplexOrder

variable {I X K : Type} [Fintype X] [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
  {T : I → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  (U : Matrix X K ℂ) (V : Matrix X (Config T) ℂ) (F : ∀ i, Rot (T i))

def tilt (p : K → ℝ) : Op X :=
  Channel.expand U (Matrix.diagonal (fun x => (Real.exp (p x) : ℂ)))

def columns := V * kron (fun i => (F i).val)

def view := Uᴴ * columns V F

def Products (L : Submodule ℝ (K → ℝ)) : Prop :=
  ∀ p ∈ L, ∃ (z : ℂ) (A : ∀ i, Op (T i)), 0 < z ∧ (∀ i, (A i).PosDef) ∧
    tilt U p * V = V * (z • kron A)

structure Fits (L : Submodule ℝ (K → ℝ)) (t : Config T → K) : Prop where
  nonzero : ∀ a, view U V F (t a) a ≠ 0
  reads : ∀ x a, view U V F x a ≠ 0 → ∀ p ∈ L, p x = p (t a)

omit [DecidableEq K] in
theorem column_iso (hv : Vᴴ * V = 1) : (columns V F)ᴴ * columns V F = 1 := by
  rw [columns,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,hv,one_mul]
  exact kron_iso _ fun i => Matrix.mem_unitaryGroup_iff'.mp (F i).property

omit [DecidableEq K] in
theorem view_iso (hv : Vᴴ * V = 1) (hs : U * Uᴴ * V = V) :
    (view U V F)ᴴ * view U V F = 1 := by
  have e : U * Uᴴ * columns V F = columns V F := by
    rw [columns,← Matrix.mul_assoc,hs]
  rw [view,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc U Uᴴ,e,column_iso _ _ hv]

omit [Fintype X] [DecidableEq K] in
theorem product_eigen (A : ∀ i, Op (T i)) (z : ℂ) (ha : ∀ i, (A i).IsHermitian) :
    ∃ (F : ∀ i, Rot (T i)) (w : Config T → ℂ),
      (z • kron A) * kron (fun i => (F i).val) =
        kron (fun i => (F i).val) * Matrix.diagonal w := by
  choose G a h using fun i => rotation_exists (ha i)
  refine ⟨G,fun x => z * ∏ i, (a i (x i) : ℂ),?_⟩
  have g (i : I) : A i * (G i).val =
      (G i).val * Matrix.diagonal (fun x => (a i x : ℂ)) := by
    have e : (G i).val * Matrix.diagonal (fun x => (a i x : ℂ)) * (G i).valᴴ = A i := h i
    rw [← e,Matrix.mul_assoc,rot_left,mul_one]
  rw [Matrix.smul_mul,kron_mul]
  ext x y
  simp only [Matrix.smul_apply,kron,of_apply,g,Matrix.mul_diagonal,smul_eq_mul,
    Finset.prod_mul_distrib]
  ring

variable {U V F} {L : Submodule ℝ (K → ℝ)} {t : Config T → K}

theorem Products.fits (h : Products U V L)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (hs : U * Uᴴ * V = V) :
    ∃ F t, Fits U V F L t := by
  obtain ⟨p,hp,hp'⟩ := separator L
  obtain ⟨z,A,_,ha,w⟩ := h p hp
  obtain ⟨G,a,g⟩ := product_eigen A z (fun i => (ha i).isHermitian)
  have hw : Matrix.diagonal (fun x => (Real.exp (p x) : ℂ)) * view U V G =
      view U V G * Matrix.diagonal a := by
    have r := congrArg (fun B => Uᴴ * B * kron (fun i => (G i).val)) w
    simp only [tilt,Channel.expand,← Matrix.mul_assoc,hu,one_mul] at r
    rw [Matrix.mul_assoc _ (z • kron A),g,← Matrix.mul_assoc] at r
    simpa only [view,columns,← Matrix.mul_assoc] using r
  have eq (x : K) (b : Config T) (hn : view U V G x b ≠ 0) : (Real.exp (p x) : ℂ) = a b := by
    have s := congrArg (fun M => M x b) hw
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm _ (a b)] at s
    exact mul_right_cancel₀ hn s
  have live (b : Config T) : ∃ x, view U V G x b ≠ 0 := by
    by_contra! e
    have r := congrArg (fun M => M b b) (view_iso U V G hv hs)
    simp [Matrix.mul_apply,e] at r
  choose f hf using live
  refine ⟨G,f,hf,fun x b hx => hp' x (f b) ?_⟩
  exact Real.exp_injective (Complex.ofReal_injective ((eq x b hx).trans (eq _ b (hf b)).symm))

end Slot.Toral

end Holant.Pauli

