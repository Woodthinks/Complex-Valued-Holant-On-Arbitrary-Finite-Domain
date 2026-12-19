import Holant.ChannelFlagLinkWalk
import Holant.ChannelFlagRegistered

/-!
# Centered weights on one fine component

An invertible pure pair has a supported permutation. Its average
weight is zero, so filler entries of nonnegative weight are always
available, and likewise in the dual. This separates the factors of a
product without using a positivity argument in the coefficient field.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Rigid

open Finset Module
open scoped Classical

variable {I K : Type} [Field K] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

open Link

variable {R : Type} [Fintype R] {P Q : R → Type}
    [∀ r, Fintype (P r)] [∀ r, Fintype (Q r)]
    [∀ r, DecidableEq (P r)] [∀ r, DecidableEq (Q r)]
    [∀ r, Nonempty (P r)]

abbrev Pairs (K : Type) [Field K] (P Q : R → Type)
    [∀ r, Fintype (P r)] [∀ r, Fintype (Q r)]
    [∀ r, DecidableEq (P r)] [∀ r, DecidableEq (Q r)] :=
  ∀ r, Map K (P r) (Q r)

def marks (M : Pairs K P Q) (a : Word P) (b : Word Q) :=
  ∀ r, (M r).val (b r) (a r) ≠ 0

def score (u : Weights ℝ P) (v : Weights ℝ Q) (a : Word P) (b : Word Q) :=
  ∑ r, (v r (b r) - u r (a r))

variable {u : Weights ℝ P} {v : Weights ℝ Q} {M N : Pairs K P Q}

omit [Fintype R] in
theorem fillers (M : Pairs K P Q) (hu : ∀ r, ∑ a, u r a = 0) (hv : ∀ r, ∑ b, v r b = 0) :
    ∃ a b, marks M a b ∧ ∀ r, u r (a r) ≤ v r (b r) := by
  have e (r : R) : ∃ a b, (M r).val b a ≠ 0 ∧ u r a ≤ v r b := by
    obtain ⟨j,hj⟩ := (M r).matching
    by_contra! hn
    have h := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hn _ _ (hj i))
    rw [j.sum_comp,hv,hu] at h
    exact lt_irrefl _ h
  choose a b h using e
  exact ⟨a,b,fun r => (h r).1,fun r => (h r).2⟩

def Upper (M : Pairs K P Q) (u : Weights ℝ P) (v : Weights ℝ Q)
    (f : Word X → K) (w : Weights ℝ X) (c : ℝ) :=
  ∀ t, f t ≠ 0 → ∀ a b, marks M a b → (∑ i, w i (t i)) + score u v a b ≤ c

variable {f d : Word X → K} {w : Weights ℝ X} {c : ℝ}

omit [∀ i, Fintype (X i)] in
theorem Upper.base (h : Upper M u v f w c)
    (hu : ∀ r, ∑ a, u r a = 0) (hv : ∀ r, ∑ b, v r b = 0) :
    ∀ t, f t ≠ 0 → ∑ i, w i (t i) ≤ c := by
  obtain ⟨a,b,hm,h₁⟩ := fillers M hu hv
  intro t ht
  have hn : 0 ≤ score u v a b := sum_nonneg (fun r _ => sub_nonneg.mpr (h₁ r))
  exact (le_add_of_nonneg_right hn).trans (h t ht a b hm)

theorem down_of_fillers (hu : ∀ r, ∑ a, u r a = 0) (hv : ∀ r, ∑ b, v r b = 0)
    (hs : ∀ a b, marks M a b → score u v a b ≤ 0) :
    ∀ r, Down (u r) (v r) (M r).val := by
  obtain ⟨a,b,hm,h₁⟩ := fillers M hu hv
  intro r j i hij
  let x := Function.update a r i
  let y := Function.update b r j
  have hx : marks M x y := by
    intro s
    by_cases h : s = r
    · subst s; simpa [x,y] using hij
    simpa [x,y,h] using hm s
  have hh := hs x y hx
  by_contra! e
  have h₂ (s : R) : 0 ≤ v s (y s) - u s (x s) := by
    by_cases h : s = r
    · subst s; simpa [x,y] using sub_nonneg.mpr e.le
    simpa [x,y,h] using sub_nonneg.mpr (h₁ s)
  exact hh.not_gt (sum_pos' (fun s _ => h₂ s)
    ⟨r,mem_univ r,by simpa [x,y] using sub_pos.mpr e⟩)

variable [DecidableEq I] [∀ i, DecidableEq (X i)]

theorem split_fine (h : Flat (fun t => d t * f t))
    (hw : ∀ i, ∑ a, w i a = 0)
    (hu : ∀ r, ∑ a, u r a = 0) (hv : ∀ r, ∑ b, v r b = 0)
    (hs : Upper M u v f w c) (hd : Upper N (-u) (-v) d (-w) (-c)) :
    (∀ i a, w i a = 0) ∧ c = 0 ∧ ∀ r, Filtered (u r) (v r) (M r) := by
  have h₁ := hs.base hu hv
  have h₂ (t : Word X) (ht : d t ≠ 0) : c ≤ ∑ i, w i (t i) := by
    have h₀ := hd.base (fun r => by simp [hu r]) (fun r => by simp [hv r]) t ht
    simpa using h₀
  have hz := dual_flat h hw h₁ h₂
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero h.mass
  have he : c = 0 := by
    simpa [hz] using le_antisymm (h₂ t (left_ne_zero_of_mul ht)) (h₁ t (right_ne_zero_of_mul ht))
  refine ⟨hz,he,fun r => (M r).filtered (down_of_fillers hu hv ?_ r)
    ((hv r).trans (hu r).symm)⟩
  intro a b hab
  simpa [hz,he] using hs t (right_ne_zero_of_mul ht) a b hab


end Rigid
end Holant.Channel.Filtration