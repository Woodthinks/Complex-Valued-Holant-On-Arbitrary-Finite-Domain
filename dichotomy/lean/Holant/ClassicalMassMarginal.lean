import Holant.ClassicalMassPinch
import Holant.ClassicalMassBlock

/-!
# Marginal spectra after all branch measurements
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Assembly Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] [∀ i, Fintype (J i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ}

theorem measured (h : ∀ i, Sectors (E i))
    (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
    (i : I) (hc : ∀ j, Commute (reduced f (Change.Bundle.one B i)) (E i j)) :
    ∑ a, reduced (project E f a) (Change.Bundle.one B i) = reduced f (Change.Bundle.one B i) := by
  let g := f ∘ (readOne B i).symm
  let T := vecMulVec g (star g)
  let K (a : Config J) := restMap (fun u => E u (a u)) i
  let V (a : Config J) := E i (a i) ⊗ₖ K a
  have hf (a : Config J) : project E f a ∘ (readOne B i).symm = V a *ᵥ g :=
    reshape (fun u => E u (a u)) f i
  have hh (a : Config J) : (V a)ᴴ = V a := by
    simp only [V,K,restMap,Matrix.conjTranspose_kronecker,kron_star,fun u => (h u).adj]
  have hk (a : Config J) : K a * K a = K a := by
    simp only [K,restMap,kron_mul,fun u => (h u).idem]
  have hv : ∑ a, V a * T = T := by
    have he : ∑ a, V a *ᵥ g = g := by
      funext x
      simp only [Finset.sum_apply,← hf,Function.comp_apply]
      exact (Finset.sum_apply _ _ _).symm.trans
        (congrFun (superpose E (f := f) (fun u => (hs u).fixed)) _)
    unfold T
    rw [← Matrix.sum_mul,Matrix.mul_vecMulVec,Matrix.sum_mulVec,he]
  have ht : left T = reduced f (Change.Bundle.one B i) := (reduced_one f i).symm
  have he (a : Config J) : reduced (project E f a) (Change.Bundle.one B i) = left (V a * T * V a) := by
    unfold T
    rw [reduced_one,hf,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,hh]
  simp only [he,← ht]
  exact collect (h i) (fun a : Config J => a i) K hk T hv (by rw [ht]; exact (hs i).fixed)
    (by rw [ht]; exact hc)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {L K : Set ℂ} {n : ℕ}

theorem measured_in (H : Physical S) (h : ∀ i, Sectors (E i))
    (hc : ∀ i, ((P i).pair (P i)).Allows S (Register.control (E i) (E i)))
    (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (∑ j, E i j))
    (hf : Available P S f) (i : I) (hl : In L (reduced f (Change.Bundle.one B i)))
    (hx : Fintype.card (B i) ≤ n) (a : Config J)
    (hk : trace (reduced (project E f a) (Change.Bundle.one B i)) ∈ K) :
    In (branchList n L K) (reduced (project E f a) (Change.Bundle.one B i)) := by
  have h₁ := ((projected H h hc hf).marginal (single P i))
  have h₂ := Filtration.Positive.Supported.commutes H
    (reduced_psd f (Change.Bundle.one B i)) ((single P i).marginal hf) (h i) (hc i) (hs i)
  exact branch_in (family_sectors h) (fun a => reduced_psd (project E f a) _)
    (compare_test H h₁ h₁) (measured h hs i h₂) (reduced_psd f _) hl hx a hk

end Mass

end Holant.Pauli

