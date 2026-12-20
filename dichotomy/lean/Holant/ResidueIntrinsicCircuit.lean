import Holant.MachinePureBond

/-! A minimal dependence through an unpaired position. Every proper
subsystem has full support and every participant is itself unpaired. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {i j : I} {s : Finset I}

structure Circuit (h : Ready f) (j : I) (s : Finset I) : Prop where
  outside : j ∉ s
  dimension : 1 < h.ranks.dim j
  free : h.Free j
  dependent : h.ranks.dependent j s
  minimum : ∀ t,t ⊂ s → h.ranks.independent j t

theorem free_circuit (h : Ready f) (j : I) (free : h.Free j)
    (hd : 1 < h.ranks.dim j) : ∃ s,s.Nonempty ∧ h.Circuit j s := by
  obtain ⟨s,hj,dep,ne,mi⟩ := h.ranks.find j hd
  exact ⟨s,ne,hj,hd,free,dep,mi⟩

namespace Circuit
variable (c : h.Circuit j s)
include c

theorem other (hi : i ∈ s) : i ≠ j := fun e => c.outside (e ▸ hi)

theorem many (hi : i ∈ s) : ({i} : Finset I) ⊂ s := by
  refine ⟨Finset.singleton_subset_iff.mpr hi,?_⟩
  intro sub
  have eq : s = {i} := Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr hi)
  have hd := c.dependent
  rw [eq] at hd
  rcases h.ranks.pair c.dimension (c.other hi) with ha|ha
  · exact (h.ranks.grows c.dimension ha).not_ge (h.ranks.drops c.dimension hd).le
  · exact c.free i ⟨c.dimension,c.other hi,ha.2⟩

theorem exchange_at (hi : i ∈ s) : h.ranks.dim i = h.ranks.dim j ∧
    h.ranks.dependent i (insert j (s.erase i)) := by
  have dep : h.ranks.dependent j (insert i (s.erase i)) := by
    rw [Finset.insert_erase hi]
    exact c.dependent
  have e := h.ranks.exchange c.dimension (Finset.notMem_erase i s) (c.other hi)
    (c.minimum _ (Finset.erase_ssubset hi)) dep
  exact ⟨e.1,e.2.2⟩

theorem full {t : Finset I} (ht : t ⊆ s) :
    (reduced f (view D t)).PosDef :=
  h.minimal_full c.outside c.dimension c.dependent c.minimum ht

theorem full_add {t : Finset I} (ht : t ⊂ s) :
    (reduced f (view D (insert j t))).PosDef := by
  have out : j ∉ t := fun e => c.outside (ht.1 e)
  refine reduced_posDef f ((view D t).add j out) _ ?_
  rw [h.product _ out c.dimension (c.minimum _ ht)]
  exact (h.full j).kronecker (c.full ht.1)

theorem complementary :
    h.ranks.independent j (insert j s)ᶜ := by
  have e : insert j (insert j s)ᶜ = sᶜ := by
    ext a
    by_cases ea : a = j
    · simp [ea,c.outside]
    · simp [ea]
  rw [Ranks.independent,e,h.ranks.pure,h.ranks.pure]
  exact c.dependent

theorem unpaired (hi : i ∈ s) : h.Free i := by
  intro k pair
  have kj : k ≠ j := by
    rintro rfl
    exact c.free i pair.flip
  have ik := c.other hi
  have ks : k ∉ s := by
    intro hk
    have full := c.full (t := {k,i}) (Finset.insert_subset hk (Finset.singleton_subset_iff.mpr hi))
    have eq := pair.2.2
    rw [h.pos (view D {k,i}),Matrix.rank_of_isUnit _ full.isUnit] at eq
    have h1 : 1 < Fintype.card (D i) := pair.1
    have lt : 1 < Fintype.card (Slice D {k,i}) := by
      let x : ({k,i} : Finset I) := ⟨i,by simp⟩
      have onto : Function.Surjective (fun z : Slice D {k,i} => z x) :=
        Function.surjective_eval x
      exact h1.trans_le (Fintype.card_le_of_surjective _ onto)
    exact lt.ne eq.symm
  have sub : insert j (s.erase i) ⊆ ({k,i} : Finset I)ᶜ := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [kj.symm,ik.symm]
    · have ne : a ≠ k := fun e => ks (e ▸ (Finset.mem_erase.mp ha).2)
      simp [ne,(Finset.mem_erase.mp ha).1]
  have out : i ∉ ({k,i} : Finset I)ᶜ := by simp
  let V := view D (insert j (s.erase i))
  have full : (reduced f V).PosDef := c.full_add (Finset.erase_ssubset hi)
  have eq := h.smaller V sub out pair.1 pair.independent
  have ind : h.ranks.independent i (insert j (s.erase i)) := by
    rw [Ranks.independent,h.pos (V.add i (fun a => out (sub a))),h.pos V,eq,
      Matrix.rank_of_isUnit _ ((h.full i).kronecker full).isUnit,
      Matrix.rank_of_isUnit _ full.isUnit,Fintype.card_prod]
    rfl
  exact (h.ranks.grows pair.1 ind).not_ge (h.ranks.drops pair.1 (c.exchange_at hi).2).le

end Circuit
end Holant.Pauli.Change.Ready
