import Holant.RecognitionDichotomy

/-! A finite sufficient list gives a bound for the first failure.
Search all eligible diagrams up to that bound. At a fixed format
one finite control table can return the first failing index of
least cost, including when there are no eligible diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Recognition
open scoped Classical
variable {n : ℕ}

private theorem least_spec (c : Fin n → ℕ) (v : Fin n → Prop) :
    ∃ r : Option (Fin n), (r = none ↔ ∀ i, v i) ∧
      ∀ i, r = some i → ¬v i ∧ ∀ j, ¬v j → c i ≤ c j := by
  by_cases h : ∀ i, v i
  · exact ⟨none,⟨fun _ => h,fun _ => rfl⟩,fun _ e => by cases e⟩
  let s := Finset.univ.filter fun i => ¬v i
  have hn : s.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨i,hi,hc⟩ := s.exists_min_image c hn
  refine ⟨some i,⟨fun e => (by cases e),fun e => (h e).elim⟩,?_⟩
  rintro j e
  cases Option.some.inj e
  exact ⟨(Finset.mem_filter.mp hi).2,
    fun k hk => hc k (Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩)⟩

theorem search_smallest {X J : Type} {enc : X → Word}
    (good : J → Prop) (size : J → ℕ) (V : X → J → Prop) (P : X → Prop)
    (fin : ∀ b, {j | size j ≤ b ∧ good j}.Finite)
    (localTest : ∀ j, Tests enc (fun x => V x j))
    (yes : ∀ x, P x → ∀ j, good j → V x j)
    (S : Finset J) (elig : ∀ j ∈ S, good j)
    (enough : ∀ x, (∀ j ∈ S, V x j) → P x) :
    ∃ (n : ℕ) (g : Fin n → J) (r : X → Option (Fin n)), Tests enc r ∧
      (∀ i, good (g i)) ∧ ∀ x, (r x = none ↔ P x) ∧
        ∀ i, r x = some i → ¬V x (g i) ∧ ∀ j, good j → ¬V x j → size (g i) ≤ size j := by
  let b := S.sup size
  let A := {j // size j ≤ b ∧ good j}
  let _ : Fintype A := (fin b).fintype
  let m := Fintype.card A
  let t : Fin m ≃ A := (Fintype.equivFin A).symm
  let g := fun i => (t i).val
  let c := size ∘ g
  let v := fun x i => V x (g i)
  have all : Tests enc v := Known.tuple fun i => localTest (g i)
  choose r hr using least_spec c
  refine ⟨m,g,r ∘ v,all.map r,fun i => (t i).property.2,fun x => ⟨?_,?_⟩⟩
  · rw [Function.comp_apply,(hr (v x)).1]
    refine ⟨fun h => enough x ?_,fun h i => yes x h _ (t i).property.2⟩
    intro j hj
    obtain ⟨i,hi⟩ := t.surjective ⟨j,Finset.le_sup (f := size) hj,elig j hj⟩
    have e : g i = j := congrArg Subtype.val hi
    rw [← e]
    exact h i
  intro i hi
  obtain ⟨bad,minimal⟩ := (hr (v x)).2 i hi
  refine ⟨bad,fun j gj neg => ?_⟩
  by_cases le : size j ≤ b
  · obtain ⟨k,hk⟩ := t.surjective ⟨j,le,gj⟩
    have e : g k = j := congrArg Subtype.val hk
    rw [← e] at neg ⊢
    exact minimal k neg
  exact (t i).property.1.trans (le_of_not_ge le)

end Holant.Oracle.Recognition
