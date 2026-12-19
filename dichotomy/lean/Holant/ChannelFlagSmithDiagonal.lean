import Holant.ChannelFlagSmithPivot

/-!
# Diagonalization over any valuation ring

Finite pivot elimination works with an arbitrary ordered value group.
Both basis changes, as well as their inverses, lie over the valuation
ring, and therefore reduce to invertible changes in the residue field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]


variable (A : ValuationSubring K)

def inc (U : (Matrix D D A)ˣ) := A.subtype.mapMatrix U.val

theorem inc_mul (U V : (Matrix D D A)ˣ) : inc A (U*V) = inc A U * inc A V :=
  map_mul A.subtype.mapMatrix U.val V.val

theorem isolate {M : Matrix D D K} {s : Finset D} {a : D}
    (h : Apart s M) (ha : a ∈ s)
    (hc : ∀ i ∈ s, A.valuation (M i a) ≤ A.valuation (M a a))
    (hr : ∀ j ∈ s, A.valuation (M a j) ≤ A.valuation (M a a)) :
    ∃ U V : (Matrix D D A)ˣ, Apart (s.erase a) (inc A U * M * inc A V) := by
  obtain ⟨U,hU,hc',hr',_⟩ := eliminate A h ha hc
  let N := inc A U * M
  have he (j : D) (hj : j ∈ s) : A.valuation (N.transpose j a) ≤ A.valuation (N.transpose a a) := by
    change A.valuation (N a j) ≤ A.valuation (N a a)
    exact (congrArg A.valuation (hr' j)).trans_le
      ((hr j hj).trans_eq (congrArg A.valuation (hr' a)).symm)
  obtain ⟨V,hV,hV',_,hV''⟩ := eliminate A hU.trans ha he
  refine ⟨U,flip V,?_⟩
  change Apart (s.erase a) (N * A.subtype.mapMatrix (flip V).val)
  rw [← flip_mul]
  apply hV.trans.after _ hV'
  exact fun i hi => (hV'' i (hc' i hi) a).trans (hc' i hi)

theorem pivot {M : Matrix D D K} {s : Finset D} (h : Apart s M) (hn : s.Nonempty) :
    ∃ a ∈ s, ∃ U V : (Matrix D D A)ˣ, Apart (s.erase a) (inc A U * M * inc A V) := by
  obtain ⟨⟨a,b⟩,hab,hm⟩ := (s ×ˢ s).exists_max_image
    (fun p : D × D => A.valuation (M p.1 p.2)) (hn.product hn)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  let q := perm (R := A) (Equiv.swap a b)
  let N := M * inc A q
  have he (i j : D) : N i j = M i (Equiv.swap a b j) := perm_action _ _ _ _ _
  have hes (j : D) (hj : j ∈ s) : Equiv.swap a b j ∈ s := by
    by_cases h₁ : j = a
    · simpa [h₁] using hb
    by_cases h₂ : j = b
    · simpa [h₂] using ha
    rwa [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hp (i : D) (hi : i ∈ s) (j : D) (hj : j ∈ s) :
      A.valuation (N i j) ≤ A.valuation (N a a) := by
    rw [he,he,Equiv.swap_apply_left]
    exact hm (i,Equiv.swap a b j) (mem_product.mpr ⟨hi,hes j hj⟩)
  obtain ⟨U,V,t⟩ := isolate A (M := N) (swap_pivot A h ha hb) ha
    (fun i hi => hp i hi a ha) (hp a ha)
  exact ⟨a,ha,U,q*V,by rw [inc_mul,← mul_assoc,mul_assoc (inc A U) M]; exact t⟩

theorem diagonalize {s : Finset D} (M : Matrix D D K) (h : Apart s M) :
    ∃ U V : (Matrix D D A)ˣ, Apart ∅ (inc A U * M * inc A V) := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨1,1,by simpa [inc] using h⟩
    obtain ⟨a,ha,U,V,t⟩ := pivot A h hn
    obtain ⟨P,Q,he⟩ := ih _ (erase_ssubset ha) _ t
    exact ⟨P*U,V*Q,by simpa only [inc_mul,mul_assoc] using he⟩


end Smith

end Holant.Channel.Filtration