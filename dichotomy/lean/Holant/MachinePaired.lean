import Holant.QuadraticNorm

/-!
# Pairing from the line test alone

Fourier inversion on the unshifted diagonal forces a constant product
on the live support. An arbitrary shift between two live entries of
the two rows then forces the same support. This deduction needs no
involution or positivity on the computational field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Characters

variable {G B K : Type} [AddCommGroup G] [AddCommGroup B]
  [Fintype G] [Fintype B] [Field K] {P : Characters G B K} {v w : G → K}

theorem Eigenlines.paired (h : P.Eigenlines v w)
    (norm : ∑ x, w x * v x = 1) (hB : (Fintype.card B : K) ≠ 0) : Paired v w := by
  have weight (x : G) (hx : v x ≠ 0) (b : B) (hb : P.expectation v w 0 b ≠ 0) :
      P.val b x = P.expectation v w 0 b :=
    mul_right_cancel₀ hx (by simpa only [add_zero] using h 0 b hb x)
  have flat (x y : G) (hx : v x ≠ 0) (hy : v y ≠ 0) : v x * w x = v y * w y := by
    have t : (∑ b, P.expectation v w 0 b * P.val b (-x)) =
        ∑ b, P.expectation v w 0 b * P.val b (-y) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : P.expectation v w 0 b = 0
      · rw [hb,zero_mul,zero_mul]
      · rw [P.neg,P.neg,weight x hx b hb,weight y hy b hb]
    rw [P.inversion,P.inversion,add_zero,add_zero,mul_assoc,mul_assoc] at t
    exact (mul_comm _ _).trans ((mul_left_cancel₀ hB t).trans (mul_comm _ _))
  refine ⟨?_,flat⟩
  have live : ∃ y, w y * v y ≠ 0 := by
    by_contra! hz
    exact zero_ne_one ((Finset.sum_eq_zero (fun y _ => hz y)).symm.trans norm)
  obtain ⟨y,hy⟩ := live
  have vy := right_ne_zero_of_mul hy
  intro x
  constructor
  · intro vx wx
    have q := flat x y vx vy
    rw [wx,mul_zero,mul_comm (v y)] at q
    exact hy q.symm
  · intro wx
    have wxy : w (y+(x-y)) ≠ 0 := by rwa [add_sub_cancel]
    obtain ⟨b,hb⟩ := P.exists_line v w hB vy wxy
    intro vx
    have q := h _ _ hb y
    rw [add_sub_cancel,vx,mul_zero] at q
    exact mul_ne_zero (P.nz _ _) vy q

end Holant.Quadratic.Characters
