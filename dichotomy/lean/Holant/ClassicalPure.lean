import Holant.ClassicalMarginal

/-!
# Rank changes of an actual pure tensor

A normalized vertex tensor with full individual supports and terminal
one-position cuts defines the rank pattern of the change lemma. This
specializes that combinatorial lemma to dependent position alphabets.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {s t u : Finset I} {i j : I}
  [Fintype X] [Fintype Y] [Fintype Z]
  {f : Config D → ℂ}

omit [Fintype X] in
theorem rest (A : Bundle D s X) (hj : j ∉ s) :
    right (reduced f (A.add j hj)) = reduced f A :=
  reduced_right f (one D j) A (by simpa using hj) (by simp)

theorem first (A : Bundle D s X) (hj : j ∉ s) :
    left (reduced f (A.add j hj)) = reduced f (one D j) :=
  reduced_left f (one D j) A (by simpa using hj) (by simp)

structure Ready (f : Config D → ℂ) : Prop where
  normalized : NormOne f
  full : ∀ j, (reduced f (one D j)).PosDef
  terminal : ∀ (j : I) (s : Finset I) (h : j ∉ s) {Y : Type} [Fintype Y]
    (A : Bundle D s Y), Terminal (reduced f (A.add j h))

namespace Ready

variable (h : Ready f)

def ranks : Ranks I where
  dim i := Fintype.card (D i)
  rank s := (reduced f (view D s)).rank
  positive s := reduced_positive f _ h.normalized
  empty := by
    have h1 : Fintype.card (Slice D ∅) = 1 := by
      simp [Slice]
    apply le_antisymm ((Matrix.rank_le_card_width _).trans_eq h1)
    exact reduced_positive f _ h.normalized
  single i := by
    classical
    rw [reduced_rank f _ (one D i),Matrix.rank_of_isUnit _ (h.full i).isUnit]
  pure s := reduced_opposite f (view D sᶜ) (view D s) (by simp)
  either j s hj := by
    classical
    have hr := (h.terminal j s hj (view D s)).ratio
    rw [first,rest,Matrix.rank_of_isUnit _ (h.full j).isUnit,
      reduced_rank f _ (view D (insert j s))] at hr
    exact hr

theorem pos (A : Bundle D s X) : h.ranks.rank s = (reduced f A).rank :=
  reduced_rank f _ A

theorem product (A : Bundle D s X) (hj : j ∉ s) (hd : 1 < h.ranks.dim j)
    (ha : h.ranks.independent j s) :
    reduced f (A.add j hj) = reduced f (one D j) ⊗ₖ reduced f A := by
  have ht := h.terminal j s hj A
  have hr := h.ranks.grows hd ha
  rw [h.pos A,h.pos (A.add j hj)] at hr
  have hh := ht.independent (by rw [rest]; exact hr)
  rw [first,rest] at hh
  exact hh

theorem surjective (A : Bundle D s X) (hj : j ∉ s) (hd : 1 < h.ranks.dim j)
    (ha : h.ranks.dependent j s) :
    Function.Surjective (contraction (reduced f (A.add j hj))) := by
  have ht := h.terminal j s hj A
  have hr := h.ranks.drops hd ha
  rw [h.pos A,h.pos (A.add j hj)] at hr
  exact ht.dependent (by rw [rest]; exact hr) (by rw [first]; exact h.full j)

theorem smaller (A : Bundle D s X) (ht : s ⊆ t)
    (hj : j ∉ t) (hd : 1 < h.ranks.dim j) (ha : h.ranks.independent j t) :
    reduced f (A.add j (fun he => hj (ht he))) = reduced f (one D j) ⊗ₖ reduced f A := by
  let B := view D (t \ s)
  have hb : Disjoint s (t \ s) := by
    rw [Finset.disjoint_left]
    exact fun _ hi hm => (Finset.mem_sdiff.mp hm).2 hi
  have he : t = s ∪ (t \ s) := by
    ext i
    by_cases hi : i ∈ s
    · simp [hi,ht hi]
    simp [hi]
  let E := A.pair B hb he
  have hb' : Disjoint (insert j s) (t \ s) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨by simp [hj],hb⟩
  have he' : insert j t = insert j s ∪ (t \ s) := by rw [Finset.insert_union,← he]
  let F := (A.add j (fun hx => hj (ht hx))).pair B hb' he'
  have h1 : left (reduced f F) = reduced f (A.add j (fun hx => hj (ht hx))) :=
    reduced_left f _ _ _ _
  have h2 : left (reduced f E) = reduced f A := reduced_left f _ _ _ _
  rw [← h1,← h2]
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [Matrix.kronecker_apply,left,Matrix.of_apply,left,Matrix.of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reduced_map f F (E.add j hj) (Equiv.prodAssoc _ _ _) (fun _ => rfl),h.product E hj hd ha]
  rfl

theorem empty_full (A : Bundle D ∅ X) (hn : NormOne f) : (reduced f A).PosDef := by
  classical
  have ha : Subsingleton X := by
    constructor
    intro x y
    obtain ⟨a,rfl⟩ := A.onto x
    obtain ⟨b,rfl⟩ := A.onto y
    rw [A.eq]
    simp
  have he : reduced f A = 1 := by
    ext x y
    obtain rfl : x = y := ha.elim _ _
    have ht := reduced_trace f A hn
    rw [trace,MatchedSpace.single_sum ha x,Matrix.diag_apply] at ht
    rw [ht,Matrix.one_apply,ite_eq_left rfl]
  rw [he]
  exact Matrix.PosDef.one

/-- Every subbundle of a minimal dependent set has full support.
One may choose each of its positions as the last one at the rank
change. Independence then descends by partial trace. -/
theorem minimal_full (hj : j ∉ t) (hd : 1 < h.ranks.dim j)
    (dep : h.ranks.dependent j t) (hm : ∀ v, v ⊂ t → h.ranks.independent j v)
    (hs : s ⊆ t) : (reduced f (view D s)).PosDef := by
  induction s using Finset.induction_on with
  | empty => exact empty_full _ h.normalized
  | @insert i s hi ih =>
    have hit : i ∈ t := hs (Finset.mem_insert_self _ _)
    have hst : s ⊆ t := fun _ he => hs (Finset.mem_insert_of_mem he)
    have hse : s ⊆ t.erase i := fun k hk => Finset.mem_erase.mpr
      ⟨fun h => hi (h ▸ hk),hst hk⟩
    have h1 : h.ranks.independent j (t.erase i) := hm _ (Finset.erase_ssubset hit)
    have h2 : h.ranks.dependent j (insert i (t.erase i)) := by
      rwa [Finset.insert_erase hit]
    have hij : i ≠ j := fun h => hj (h ▸ hit)
    obtain ⟨he,hl,_⟩ := h.ranks.exchange hd (Finset.notMem_erase i t) hij h1 h2
    refine reduced_posDef f ((view D s).add i hi) _ ?_
    rw [h.smaller _ hse (Finset.notMem_erase i t) (by rwa [he]) hl]
    exact (h.full i).kronecker (ih hst)


end Ready

end Change

end Holant.Pauli

