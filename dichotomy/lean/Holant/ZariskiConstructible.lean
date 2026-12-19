import Holant.ZariskiNormalization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! Agreement of ordinary and Zariski closures for relatively Zariski-open
subsets of a complex affine algebraic set. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set

variable {I : Type}

def vanishingIdeal (S : Set (I → ℂ)) : Ideal (MvPolynomial I ℂ) :=
  ⨅ x : S, RingHom.ker (MvPolynomial.eval x.val)

theorem mem_vanishingIdeal {S : Set (I → ℂ)} {p : MvPolynomial I ℂ} :
    p ∈ vanishingIdeal S ↔ ∀ x ∈ S, MvPolynomial.eval x p = 0 := by
  simp only [vanishingIdeal, Submodule.mem_iInf, RingHom.mem_ker, Subtype.forall]

theorem idealPoints_vanishingIdeal (S : Set (I → ℂ)) : idealPoints (vanishingIdeal S) = hull S := by
  ext x
  simp only [idealPoints, mem_vanishingIdeal, mem_ofPred_eq, hull]

theorem closure_eq_hull_of_principal_neighborhoods [Fintype I]
    {L : Ideal (MvPolynomial I ℂ)} {S : Set (I → ℂ)} (hS : S ⊆ idealPoints L)
    (hopen : ∀ x ∈ S, ∃ p : MvPolynomial I ℂ, MvPolynomial.eval x p ≠ 0 ∧
      {w | w ∈ idealPoints L ∧ MvPolynomial.eval w p ≠ 0} ⊆ S) :
    closure S = hull S := by
  apply (closure_minimal (subset_hull S) (hull_closed S)).antisymm
  classical
  let components := {J : Ideal (MvPolynomial I ℂ) | J ∈ L.minimalPrimes ∧
    (idealPoints J ∩ S).Nonempty}
  let : Fintype components := ((L.finite_minimalPrimes_of_isNoetherianRing _).subset
    (show components ⊆ L.minimalPrimes from fun _ h => h.1)).fintype
  have hd (J : components) : idealPoints J.val ⊆ closure S := by
    obtain ⟨w, hwJ, hwS⟩ := J.property.2
    have : J.val.IsPrime := J.property.1.isPrime
    obtain ⟨p, hwp, hp⟩ := hopen w hwS
    have hpn : p ∉ J.val := fun h => hwp (hwJ p h)
    intro y hy
    apply closure_mono _ (mem_closure_idealPoints_nonzero hpn hy)
    intro z hz
    exact hp ⟨fun a ha => hz.1 a (J.property.1.le ha), hz.2⟩
  have hs (w : I → ℂ) (hw : w ∈ S) : ∃ J : components, w ∈ idealPoints J.val := by
    let P := RingHom.ker (MvPolynomial.eval w)
    have : P.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval w)
    have hle : L ≤ P := fun p hp => RingHom.mem_ker.mpr (hS hw p hp)
    obtain ⟨J, hJ, hJP⟩ := Ideal.exists_minimalPrimes_le hle
    have hwJ : w ∈ idealPoints J := fun p hp => RingHom.mem_ker.mp (hJP hp)
    exact ⟨⟨J, hJ, ⟨w, hwJ, hw⟩⟩, hwJ⟩
  intro x hx
  by_contra hxc
  have hpoly (J : components) : ∃ p : MvPolynomial I ℂ, p ∈ J.val ∧ MvPolynomial.eval x p ≠ 0 := by
    by_contra! h
    exact hxc (hd J h)
  choose ps hps hne using hpoly
  have hvanish : ∀ w ∈ S, MvPolynomial.eval w (∏ J, ps J) = 0 := by
    intro w hw
    obtain ⟨J, hJ⟩ := hs w hw
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ J) (hJ (ps J) (hps J))
  have hzero := hx (∏ J, ps J) hvanish
  rw [map_prod] at hzero
  exact (Finset.prod_ne_zero_iff.mpr (fun J _ => hne J)) hzero

theorem closure_eq_hull_principal_neighborhoods [Fintype I]
    {T S : Set (I → ℂ)} (hT : hull T = T) (hS : S ⊆ T)
    (hopen : ∀ x ∈ S, ∃ g : (I → ℂ) → ℂ, Regular g ∧ g x ≠ 0 ∧
      {w | w ∈ T ∧ g w ≠ 0} ⊆ S) : closure S = hull S := by
  have he : idealPoints (vanishingIdeal T) = T := (idealPoints_vanishingIdeal T).trans hT
  apply closure_eq_hull_of_principal_neighborhoods (he.symm ▸ hS)
  intro x hx
  obtain ⟨_, ⟨p, hp⟩, hg, hn⟩ := hopen x hx
  refine ⟨p, ?_, ?_⟩
  · simpa only [hp] using hg
  · simpa only [he, hp] using hn

end Holant.Interpolation
