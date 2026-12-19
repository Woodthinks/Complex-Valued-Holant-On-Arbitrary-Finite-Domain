import Mathlib.RingTheory.HahnSeries.HahnEmbedding
import Mathlib.Tactic.Linarith

/-!
# Finite systems of inequalities in arbitrary value groups

The Hahn embedding provides a first nonzero coordinate on a finite
set of positive values. Successively adding finer coordinates, with a
large multiplier on the preceding ones, preserves all required signs.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset HahnSeries
open scoped Classical

variable {M : Type} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

theorem split_values {s : Finset M} (hn : s.Nonempty) (h : ∀ x ∈ s, 0 < x) :
    ∃ f : M →+ ℝ, (∀ x ∈ s, 0 ≤ f x) ∧ ∃ x ∈ s, 0 < f x := by
  obtain ⟨F,hF,_⟩ := hahnEmbedding_isOrderedAddMonoid M
  have hm : StrictMono F := Monotone.strictMono_of_injective (OrderHomClass.monotone F) hF
  have hl (x : s) : 0 < F x := by simpa only [map_zero] using hm (h _ x.property)
  choose i hi using fun x : s => (HahnSeries.lt_iff _ _).mp (hl x)
  obtain ⟨a,_,ha⟩ := univ.exists_min_image i (univ_nonempty_iff.mpr hn.to_subtype)
  let f : M →+ ℝ :=
    { toFun := fun m => (ofLex (F m)).coeff (i a)
      map_zero' := by simp
      map_add' := by intro x y; simp }
  refine ⟨f,?_,a.val,a.property,?_⟩
  · intro x hx
    let y : s := ⟨x,hx⟩
    change 0 ≤ (ofLex (F y)).coeff (i a)
    rcases (ha y (mem_univ _)).eq_or_lt with e|e
    · rw [e]
      simpa using (hi y).2.le
    · exact le_of_eq (by simpa using (hi y).1 _ e)
  · simpa [f] using (hi a).2

theorem positive_values (s : Finset M) (h : ∀ x ∈ s, 0 < x) :
    ∃ f : M →+ ℝ, ∀ x ∈ s, 0 < f x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · exact ⟨0,by simp⟩
    obtain ⟨f,hf,a,ha,he⟩ := split_values hn h
    let t := s.filter fun x => f x = 0
    have hsub : t ⊆ s := filter_subset _ _
    have ht : t ⊂ s := ⟨hsub,fun hs => he.ne' ((mem_filter.mp (hs ha)).2)⟩
    obtain ⟨g,hg⟩ := ih t ht (fun x hx => h _ (hsub hx))
    obtain ⟨b,_,hb⟩ := s.exists_max_image (fun x => -g x / f x) hn
    let c := -g b / f b + 1
    refine ⟨c • f + g,fun x hx => ?_⟩
    change 0 < c * f x + g x
    rcases (hf x hx).eq_or_lt with e|e
    · rw [← e,mul_zero,zero_add]
      exact hg x (mem_filter.mpr ⟨hx,e.symm⟩)
    · have hi : -g x / f x < c := (hb x hx).trans_lt (lt_add_one _)
      linarith [(div_lt_iff₀ e).mp hi]

theorem signs (s : Finset M) :
    ∃ f : M →+ ℝ, ∀ x ∈ s, (0 < x → 0 < f x) ∧ (x < 0 → f x < 0) := by
  let t := (s ∪ s.image Neg.neg).filter fun x => 0 < x
  obtain ⟨f,hf⟩ := positive_values t fun _ hx => (mem_filter.mp hx).2
  refine ⟨f,fun x hx => ⟨fun h => hf x (mem_filter.mpr ⟨mem_union_left _ hx,h⟩),fun h => ?_⟩⟩
  have e := hf (-x) (mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hx),neg_pos.mpr h⟩)
  rwa [map_neg,neg_pos] at e


end Smith

end Holant.Channel.Filtration