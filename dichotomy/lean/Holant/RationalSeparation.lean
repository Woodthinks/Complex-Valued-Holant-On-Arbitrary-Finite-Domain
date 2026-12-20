import Mathlib.Algebra.MvPolynomial.CommRing
import Holant.Cone
import Holant.RationalFixed
import Holant.RationalClear
import Holant.Noetherian

/-! Descent to integer coefficients by minimal support. If f vanishes
on the locus and separates x using as few monomials as possible, subtract
a scalar multiple of any conjugate to cancel one monomial. The result
vanishes at x as well. Hence all ratios of coefficients are rational. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Interpolation
open MvPolynomial
open scoped Classical

variable {ι : Type} {S : Set (ι → ℂ)} {x : ι → ℂ}

private def Separates (S : Set (ι → ℂ)) (x : ι → ℂ) (p : MvPolynomial ι ℂ) : Prop :=
  (∀ y ∈ S, eval y p = 0) ∧ eval x p ≠ 0

private theorem cancel_support {p q : MvPolynomial ι ℂ}
    (sub : q.support ⊆ p.support) {i : ι →₀ ℕ} (hi : i ∈ p.support) :
    (C (q.coeff i) * p - C (p.coeff i) * q).support.card < p.support.card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    by_contra h
    have hq : j ∉ q.support := fun e => h (sub e)
    rw [mem_support_iff,not_ne_iff] at h hq
    exact (mem_support_iff.mp hj) (by simp only [coeff_sub,coeff_C_mul,h,hq,mul_zero,sub_self])
  · intro e
    exact (mem_support_iff.mp (e hi)) (by rw [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm,sub_self])

private theorem ratio_at_point {p q : MvPolynomial ι ℂ} (hp : Separates S x p)
    (least : ∀ f, Separates S x f → p.support.card ≤ f.support.card)
    (hq : ∀ y ∈ S, eval y q = 0) (sub : q.support ⊆ p.support) (i : ι →₀ ℕ) :
    q.coeff i * eval x p = p.coeff i * eval x q := by
  by_cases hi : i ∈ p.support
  · by_contra ne
    refine (cancel_support sub hi).not_ge (least _ ⟨?_,?_⟩)
    · intro y hy
      simp only [map_sub,map_mul,eval_C,hp.1 y hy,hq y hy,mul_zero,sub_self]
    simpa only [map_sub,map_mul,eval_C,sub_ne_zero] using ne
  have hq' : i ∉ q.support := fun e => hi (sub e)
  rw [mem_support_iff,not_ne_iff] at hi hq'
  rw [hi,hq',zero_mul,zero_mul]

/-- A point outside an automorphism-invariant algebraic locus is
separated by one integer polynomial. -/
theorem integer_separator (closed : hull S = S)
    (inv : ∀ (σ : ℂ ≃+* ℂ) (y : ι → ℂ), y ∈ S → σ ∘ y ∈ S) (outside : x ∉ S) :
    ∃ g : MvPolynomial ι ℤ, (∀ y ∈ S, eval₂ (algebraMap ℤ ℂ) y g = 0) ∧
      eval₂ (algebraMap ℤ ℂ) x g ≠ 0 := by
  have ex : ∃ n, ∃ f : MvPolynomial ι ℂ, Separates S x f ∧ f.support.card = n := by
    by_contra h
    apply outside
    rw [← closed]
    exact fun f hf => Classical.byContradiction fun hn => h ⟨_,f,⟨hf,hn⟩,rfl⟩
  obtain ⟨p,hp,hc⟩ := Nat.find_spec ex
  have least (f) (hf : Separates S x f) : p.support.card ≤ f.support.card :=
    hc.trans_le (Nat.find_min' ex ⟨f,hf,rfl⟩)
  have nz : p ≠ 0 := fun e => hp.2 (by rw [e,map_zero])
  obtain ⟨d,hd⟩ := support_nonempty.mpr nz
  have nd := mem_support_iff.mp hd
  let r := C (p.coeff d)⁻¹ * p
  have fixed (i : ι →₀ ℕ) : ∃ a : ℚ, (a : ℂ) = r.coeff i := by
    apply complex_fixed_rational
    intro σ
    let q := MvPolynomial.map σ.toRingHom p
    have hq (y : ι → ℂ) (hy : y ∈ S) : eval y q = 0 := by
      have hs := MvPolynomial.map_eval σ.toRingHom (σ.symm ∘ y) p
      have id : σ.toRingHom ∘ (σ.symm ∘ y) = y := funext fun _ => σ.apply_symm_apply _
      rw [hp.1 _ (inv σ.symm y hy),map_zero,id] at hs
      exact hs.symm
    have eq (j) : σ (p.coeff j) * eval x p = p.coeff j * eval x q := by
      have rel := ratio_at_point hp least hq (support_map_subset _ _) j
      rw [show q = MvPolynomial.map σ.toRingHom p from rfl,coeff_map] at rel
      exact rel
    have hd' : σ (p.coeff d) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr nd
    simp only [r,coeff_C_mul,← div_eq_inv_mul,map_div₀]
    rw [div_eq_div_iff hd' nd]
    apply mul_right_cancel₀ hp.2
    calc
      _ = σ (p.coeff i) * eval x p * p.coeff d := by ring
      _ = p.coeff i * eval x q * p.coeff d := by rw [eq i]
      _ = _ := by rw [mul_assoc (p.coeff i) (σ (p.coeff d)),eq d]; ring
  obtain ⟨g,hg⟩ := clear_integer_equation r fixed
  refine ⟨g,fun y hy => (hg y).mpr ?_,fun h => ?_⟩
  · simp only [r,map_mul,eval_C,hp.1 _ hy,mul_zero]
  exact (mul_ne_zero (inv_ne_zero nd) hp.2) (by simpa only [r,map_mul,eval_C] using (hg x).mp h)

theorem finite_integer_equations [Finite ι] (closed : hull S = S)
    (inv : ∀ (σ : ℂ ≃+* ℂ) (y : ι → ℂ), y ∈ S → σ ∘ y ∈ S) :
    ∃ L : Finset (MvPolynomial ι ℤ), ∀ x, x ∈ S ↔
      ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) x f = 0 := by
  let P := {f : MvPolynomial ι ℤ // ∀ y ∈ S, eval₂ (algebraMap ℤ ℂ) y f = 0}
  obtain ⟨s,hs⟩ := Directed.finite_zero_subfamily (fun i : P => i.val)
  refine ⟨s.image Subtype.val,fun x => ⟨?_,?_⟩⟩
  · intro hx f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact i.property _ hx
  intro h
  by_contra hn
  obtain ⟨f,hf,e⟩ := integer_separator closed inv hn
  have all := (hs (eval₂Hom (algebraMap ℤ ℂ) x)).mpr
    (fun i hi => h i.val (Finset.mem_image_of_mem Subtype.val hi))
  exact e (all ⟨f,hf⟩)

end Holant.Interpolation
