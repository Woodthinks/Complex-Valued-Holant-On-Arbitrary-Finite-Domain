import Holant.SixInterpolate
import Holant.SixExpansion
import Holant.ChannelRotation

/-! Interpolating the mixed spectrum of one diagonalizable matrix. -/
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

theorem interpolate {S : Set V} (u : I → V) (p q : I → ℂ)
    (h : ∀ n : ℕ, 0 < n → Has S (∑ i, p i ^ n • u i))
    (zero : ∀ a, rate p a = 0 → rate q a = 0)
    (same : ∀ a b, rate p a = rate p b → rate q a = rate q b) :
    Has S (∑ i, q i • u i) := by
  rw [Has,expansion]
  apply transfer _ _ _ _ _ zero same
  intro n hn
  have hm := h n hn
  unfold Has at hm
  rw [expansion] at hm
  simp only [rate_pow] at hm
  exact hm

open Channel Gauge Channel.Corners Matrix
variable [DecidableEq I]

theorem diagonal_interpolation {S : Set (Op I)} (U : Rot I) (p q : I → ℂ)
    (h : ∀ n : ℕ, 0 < n → Has S ((rotateDiagonal U p) ^ n))
    (zero : ∀ a, rate p a = 0 → rate q a = 0)
    (same : ∀ a b, rate p a = rate p b → rate q a = rate q b) :
    Has S (rotateDiagonal U q) := by
  let b (i : I) := rotateDiagonal U (Pi.single i 1)
  have hs (f : I → ℂ) : rotateDiagonal U f = ∑ i, f i • b i := by
    have he : Matrix.diagonal f = ∑ i, f i • Matrix.diagonal (Pi.single i 1) := by
      ext x y
      by_cases hxy : x = y
      · subst y; simp [Matrix.sum_apply,Pi.single_apply]
      simp [Matrix.sum_apply,hxy]
    unfold b rotateDiagonal
    rw [he,map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  rw [hs]
  apply interpolate _ p q _ zero same
  intro n hn
  rw [← hs]
  have he : ∀ n : ℕ, rotateDiagonal U (fun i => p i ^ n) = rotateDiagonal U p ^ n := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero]
      exact rotateDiagonal_one U
    | succ m ih =>
      rw [pow_succ,← ih,rotateDiagonal_mul]
      exact congrArg _ (funext fun i => pow_succ _ _)
  rw [he]
  exact h n hn

end Holant.Six
