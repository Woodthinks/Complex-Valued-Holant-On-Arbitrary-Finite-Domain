import Holant.ChannelFlagScanCount

/-!
# Distinguishing position labels without lifting their weights

Maximize the real total weight over all completions of the smaller
coordinate. Inserting the larger coordinate produces a total label
missing from the original list. Its multiplicity remains positive at
every prime larger than the ambient dimension.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

variable (p : D → D) (m : ∀ j, X j → D)

def Additive : Prop :=
  ∃ (z : D → ℝ) (u : ∀ j, X j → ℝ) (c : ℝ),
    (∀ x, z (p (e x)) = (∑ j, u j (x j)) + c) ∧
    ∀ j a b, m j a ≠ m j b → u j a ≠ u j b

variable [Nonempty (Word X)]

omit [Fintype D] in
theorem fewer {z : D → ℝ} {a b : X i}
    (h : ∀ x : Word X, x i = a → z (p (e x)) < z (p (e (freeze x i b)))) :
    ∃ t, counts e i p t a = 0 ∧ counts e i p t b ≠ 0 := by
  let s := univ.filter fun x : Word X => x i = a
  obtain ⟨y⟩ := ‹Nonempty (Word X)›
  have hn : s.Nonempty := ⟨freeze y i a,mem_filter.mpr ⟨mem_univ _,same _ _ _⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image s (fun q => z (p (e q))) hn
  let t := p (e (freeze x i b))
  refine ⟨t,?_,card_ne_zero.mpr ⟨freeze x i b,
    mem_filter.mpr ⟨mem_univ _,same _ _ _,rfl⟩⟩⟩
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨k,f⟩ := (mem_filter.mp hq).2
  have hh : z (p (e q)) ≤ z (p (e x)) := hm q (mem_filter.mpr ⟨mem_univ _,k⟩)
  rw [f] at hh
  exact (h x (mem_filter.mp hx).2).not_ge hh

omit [Fintype D] in
theorem distinct (ha : Additive e p m) (a b : X i) (h : m i a ≠ m i b) :
    ∃ t, counts e i p t a ≠ counts e i p t b := by
  obtain ⟨z,u,c,hz,hu⟩ := ha
  have hlt (a b : X i) (he : u i a < u i b) : ∃ t, counts e i p t a ≠ counts e i p t b := by
    have hl (x : Word X) (hx : x i = a) : z (p (e x)) < z (p (e (freeze x i b))) := by
      rw [hz,hz,add_lt_add_iff_right,← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase _ (fun j => u j ((freeze x i b) j)) (mem_univ i),hx,same]
      have eq : ∑ j ∈ univ.erase i, u j (x j) =
          ∑ j ∈ univ.erase i, u j (freeze x i b j) :=
        sum_congr rfl fun j hj => congrArg (u j) (within x i b j (mem_erase.mp hj).1).symm
      rw [eq]
      exact add_lt_add_left he _
    obtain ⟨t,ht,hn⟩ := fewer e i p hl
    exact ⟨t,ht.symm ▸ Ne.symm hn⟩
  rcases lt_or_gt_of_ne (hu _ _ _ h) with he|he
  · exact hlt a b he
  obtain ⟨t,ht⟩ := hlt b a he
  exact ⟨t,ht.symm⟩

theorem cast_distinct (ha : Additive e p m) (hp : Fintype.card D < ringChar K)
    (a b : X i) (h : m i a ≠ m i b) :
    ∃ t, (counts e i p t a : K) ≠ (counts e i p t b : K) := by
  obtain ⟨t,ht⟩ := distinct e i p m ha a b h
  refine ⟨t,?_⟩
  rw [Ne,CharP.cast_eq_iff_mod_eq K (ringChar K),
    Nat.mod_eq_of_lt ((counts_bound e i p t a).trans_lt hp),
    Nat.mod_eq_of_lt ((counts_bound e i p t b).trans_lt hp)]
  exact ht


end ReplayOp
end Holant.Channel.Filtration