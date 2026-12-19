import Holant.ChannelFlagBooksMetric
import Holant.ScalarPalette

/-! Recover the modulus of a common projective scalar from the norm
of the same array before the fourth-root correction. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Sites.Selection
namespace Modulus

open Channel.Filtration.Spectra PhaseFlow.Palette
open scoped Classical
variable {X : Type} [Fintype X] {K Q L : Set ℂ} {n : ℕ}

def sumList (K Q : Set ℂ) (n : ℕ) :=
  sums n ((fun a : ℂ => a * star a) '' Set.image2 (· * ·) Q K)

def radii (K Q L : Set ℂ) (n : ℕ) :=
  roots (Set.image2 (· / ·) (sumList K Q n) L) 2

def templates (K Q L : Set ℂ) (n : ℕ) :=
  Set.image2 (· / ·) K (radii K Q L n)

theorem finite (hk : K.Finite) (hq : Q.Finite) (hl : L.Finite) (n : ℕ) :
    (templates K Q L n).Finite := by
  have hs : (sumList K Q n).Finite := sums_finite ((hq.image2 _ hk).image _) _
  exact hk.image2 _ (finite_roots (hs.image2 _ hl) _)

theorem norm_star (b : ℂ) : (‖b‖ : ℂ)^2 = b * star b := by
  rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    Complex.star_def,mul_comm]

theorem adjusted {u g q : X → ℂ} {b : ℂ}
    (hg : ∀ x,b * g x ∈ K)
    (hq : ∀ x,q x ∈ Q)
    (hu : ∀ x,u x = q x * g x)
    (hc : Fintype.card X ≤ n) :
    (‖b‖ : ℂ)^2 * magnitude u ∈ sumList K Q n := by
  rw [norm_star,magnitude,dotProduct,Finset.mul_sum]
  apply sum_mem _ hc
  intro x
  refine ⟨_,Set.mem_image2_of_mem (hq x) (hg x),?_⟩
  rw [Pi.star_apply,hu]
  simp only [star_mul']
  ring

theorem normalize {u g q : X → ℂ} {b : ℂ} (hb : b ≠ 0)
    (hg : ∀ x,b * g x ∈ K)
    (hq : ∀ x,q x ∈ Q) (hn : ∀ x,q x ≠ 0)
    (hu : ∀ x,u x = q x * g x) (h : g ≠ 0)
    (hm : magnitude u ∈ L)
    (hc : Fintype.card X ≤ n) :
    ∃ (c : ℂ) (f : X → ℂ), star c * c = 1 ∧
      (∀ x,g x = c * f x) ∧ ∀ x,f x ∈ templates K Q L n := by
  have hn' : u ≠ 0 := by
    intro he
    apply h
    funext x
    exact (mul_eq_zero.mp ((hu x).symm.trans (congrFun he x))).resolve_left (hn x)
  have he := magnitude_ne hn'
  have hr : (‖b‖ : ℂ) ∈ radii K Q L n :=
    root (by decide : 0 < 2) le_rfl
      ⟨_,adjusted hg hq hu hc,_,hm,mul_div_cancel_right₀ _ he⟩
  have h₀ : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
  refine ⟨‖b‖ / b, fun x => (b * g x) / ‖b‖,?_,fun x => ?_,
    fun x => Set.mem_image2_of_mem (hg x) hr⟩
  · rw [star_div₀,← mul_div_mul_comm,Complex.star_def,Complex.conj_ofReal,← pow_two,norm_star,
      Complex.star_def,mul_comm b,div_self (mul_ne_zero (by simp [hb]) hb)]
  field_simp

end Modulus
end Holant.Pauli.Sites.Selection
