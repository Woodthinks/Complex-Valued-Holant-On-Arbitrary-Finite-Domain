import Holant.ChannelFlagShear

/-!
# Factoring the unipotent part

Process rows from largest to smallest first weight. Each shear moves
to the right hand factor and is upper triangular for the opposite
second weight. The left hand remainder is lower for the second weight.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Triangular

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


variable {z w : D → ℝ} {g : (Matrix D D K)ˣ}

theorem process (w : D → ℝ) (s : Finset D) (hg : Strict z g)
    (order : ∀ k ∉ s, ∀ i ∈ s, z i ≤ z k)
    (done : ∀ k ∉ s, ∀ j, g.val k j ≠ 0 → w k ≤ w j) :
    ∃ A B : (Matrix D D K)ˣ, g = A * B ∧ Iso w w A ∧ Iso (-w) (-w) B := by
  induction s using Finset.strongInduction generalizing g with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with e|hs
    · refine ⟨g,1,(mul_one _).symm,down_iso ?_,Iso.one _⟩
      exact fun k => done k (by rw [e]; simp)
    obtain ⟨i,hi,hm⟩ := s.exists_max_image z hs
    have ord : ∀ k ∉ s.erase i, ∀ j ∈ s.erase i, z j ≤ z k := by
      intro k hk j hj
      by_cases e : k = i
      · exact e.symm ▸ hm _ (mem_of_mem_erase hj)
      · exact order k (fun h => hk (mem_erase.mpr ⟨e,h⟩)) _ (mem_of_mem_erase hj)
    have ready : ∀ k ∉ s.erase i, ∀ j, (g * strip g w i).val k j ≠ 0 → w k ≤ w j := by
      intro k hk j h
      by_cases e : k = i
      · subst k
        exact hg.cleared _ _ _ h
      · have hn : k ∉ s := fun h => hk (mem_erase.mpr ⟨e,h⟩)
        rw [hg.unmoved w i k (order k hn i hi) e] at h
        exact done k hn j h
    obtain ⟨A,B,h,hA,hB⟩ := ih (s.erase i) (erase_ssubset hi) (hg.stable w i) ord ready
    refine ⟨A,B * (strip g w i)⁻¹,?_,hA,hB.mul (strip_inv _ _ _)⟩
    rw [← mul_assoc,← h,mul_inv_cancel_right]

theorem Strict.factor (hg : Strict z g) (w : D → ℝ) :
    ∃ A B : (Matrix D D K)ˣ, g = A * B ∧ Iso w w A ∧ Iso (-w) (-w) B :=
  process w univ hg (by simp) (by simp)

theorem Iso.split (hg : Iso z z g) (w : D → ℝ) :
    ∃ A B : (Matrix D D K)ˣ, g = A * B * hg.core ∧ Iso w w A ∧ Iso (-w) (-w) B := by
  have h : Iso z z (g * hg.core⁻¹) := hg.mul hg.core_iso.inv
  have hc : h.core = 1 := by
    rw [Iso.core_mul hg hg.core_iso.inv]
    have he : hg.core_iso.inv.core = hg.core⁻¹ := by
      apply Units.ext
      change cut z z (cut z z g.inv) = cut z z g.inv
      ext i j
      by_cases e : z i = z j <;> simp [cut,e]
    rw [he,mul_inv_cancel]
  obtain ⟨A,B,he,h₁,h₂⟩ := (strict_of_core h hc).factor w
  exact ⟨A,B,by rw [← he,inv_mul_cancel_right],h₁,h₂⟩


end Triangular

end Holant.Channel.Filtration