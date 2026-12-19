import Holant.SixDiagonal
import Holant.ChannelPowers

/-! Positive powers, including negative exponents on the support,
preserve the synchronized three-ket, three-bra linear span. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

variable {I : Type} [Fintype I]
open Matrix Channel Gauge Channel.Corners
open scoped MatrixOrder ComplexOrder

omit [Fintype I] in
theorem rate_apply (p : I → ℂ) (ψ : ℂ →*₀ ℂ)
    (h : ∀ i, star (ψ (p i)) = ψ (star (p i))) (a : Word I) :
    rate (ψ ∘ p) a = ψ (rate p a) := by
  simp only [rate,Function.comp_apply,h,map_prod,map_mul]

variable [DecidableEq I] {L : Set (Op I)}

theorem positive_power {R : Op I} (hp : R.PosSemidef) (t : ℝ)
    (h : ∀ n : ℕ, 0 < n → Has L (R ^ n)) : Has L (powerAt hp t) := by
  let p := fun i => (hp.isHermitian.eigenvalues i : ℂ)
  let ψ := powerSpecialization t
  have hψ : ψ ∘ p = fun i => if hp.isHermitian.eigenvalues i = 0
      then (0 : ℂ) else (hp.isHermitian.eigenvalues i ^ t : ℝ) :=
    funext fun i => powerSpecialization_real t (hp.eigenvalues_nonneg i)
  have hh (i : I) : star (ψ (p i)) = ψ (star (p i)) := by
    rw [show star (p i) = p i by simp [p]]
    have he : ψ (p i) = _ := congrFun hψ i
    rw [he]
    split <;> simp
  have hg := rate_apply p ψ hh
  have he : rotateDiagonal hp.isHermitian.eigenvectorUnitary p = R :=
    hp.isHermitian.spectral_theorem.symm
  unfold powerAt
  rw [← hψ]
  apply diagonal_interpolation _ p _ _ _ _
  · rwa [he]
  · intro a ha; rw [hg,ha,map_zero]
  intro a b hab
  rw [hg,hg,hab]

end Holant.Six
