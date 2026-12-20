import Holant.BinaryColumns

/-! Port partitions for arbitrary alphabets, including labels of odd
arity. A component may expose one end, two ends, or just a scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.BinaryFactors
open Structure
open scoped Classical

variable {D B : Type} {F : Alphabet D} {n : ℕ}

theorem Factored.cuts {f : Tensor D n} (h : Factored f) (hn : 0 < n) :
    ∃ s : Finset (Fin n), 0 < s.card ∧ s.card ≤ 2 ∧ Splits f s := by
  obtain ⟨J,fin,p,g,hs,hl,hf⟩ := h
  let i := p ⟨0,hn⟩
  let s := Finset.univ.filter fun a => p a = i
  refine ⟨s,Finset.card_pos.mpr ⟨⟨0,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩,
    ?_,g i,fun x => ∏ j ∈ Finset.univ.erase i, g j x,?_,?_,?_⟩
  · simpa only [Fintype.card_subtype] using hs i
  · exact fun x y hxy => hl i x y (fun a ha => hxy a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
  · intro x y hxy
    refine Finset.prod_congr rfl fun j hj => hl j x y ?_
    intro a ha
    exact hxy a (Finset.mem_compl.mpr fun h => (Finset.mem_erase.mp hj).1
      (ha.symm.trans (Finset.mem_filter.mp h).2))
  · intro x
    exact (hf x).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem Factored.not_indecomposable {f : Tensor D n} (h : Factored f) (hn : 2 < n) :
    ¬ Indecomposable f := by
  obtain ⟨s,hp,hb,cut⟩ := h.cuts (by omega)
  exact fun bad => bad.2 s hp (by omega) cut

variable [Fintype D] [DecidableEq D] [Nonempty D]

theorem factored_diagram [Fintype B] (h : ∀ i, Factored (F.entry i)) (G : Diagram F B) :
    Factored G.eval := by
  have he (i : F.Label) : Factored (F.table i) := by
    cases i with
    | none => exact short_factor _ (by change Fintype.card (Fin 2) ≤ 2; rw [Fintype.card_fin])
    | some i => exact h i
  have p := factored_product (fun v => F.table (G.graph.label v)) (fun _ => he _)
  exact factored_trace (p.rename G.graph.pin)

theorem passes_factored (h : ∀ i, Factored (F.entry i)) : Directed.Passes F := by
  intro G
  by_contra hf
  exact ((factored_diagram h G).rename Directed.order.symm).not_indecomposable
    (by decide) (failure_indecomposable hf)

theorem passes_binary (h : ∀ i, F.arity i ≤ 2) : Directed.Passes F :=
  passes_factored (fun i => short_factor _ (by rw [Fintype.card_fin]; exact h i))

end Holant.BinaryFactors
