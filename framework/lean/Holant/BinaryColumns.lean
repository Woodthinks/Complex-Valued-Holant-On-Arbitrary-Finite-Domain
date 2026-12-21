import Holant.BinaryGauge
import Holant.BinarySingleton
import Holant.CoverSeparation
import Holant.Dichotomy

/-! Complexity of the four structural columns. A failed bouquet
cannot have a rank-one flattening on any nontrivial cut. This statement
concerns the original tensor, before any change of basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.BinaryFactors
open Structure _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def numbered (G : Gadget F) : Diagram F (Fin 4) where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := G.graph.label
    pin := G.graph.pin.trans (Equiv.sumCongr (Equiv.refl _) order.symm) }

theorem numbered_eval (G : Gadget F) : (numbered G).eval = ordered G.eval := by
  funext x
  unfold ordered Diagram.eval Wiring.eval Wiring.term
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (G.graph.label v))
  funext i
  dsimp only [numbered,Wiring.port,Equiv.trans_apply,Equiv.sumCongr_apply]
  cases G.graph.pin ⟨v,i⟩ <;> rfl

variable [Nonempty D]

theorem failure_indecomposable {T : Four D} (hf : ¬PassesBase T) :
    Indecomposable (ordered T) := by
  have np : ¬ Pairing (ordered T) := mt passes_pairing hf
  have ne : ordered T ≠ 0 := by
    intro hz
    refine np ((pairing_four_iff _).mpr ⟨{0,1},by decide,?_⟩)
    rw [hz, splits_iff_minors]
    exact fun _ _ => rfl
  by_contra nr
  obtain ⟨s,hs,split⟩ := singleton_split_of_nonpairing ne np nr
  obtain ⟨U,hU,e⟩ := paired_values_of_singleton T s hs split
  exact hf ((Invariant.passes_of_values e).mpr (passes_pairing hU))

theorem failure_column (hf : ¬Passes F) : InColumn F .Q := by
  obtain ⟨G,hG⟩ := not_forall.mp hf
  refine ⟨numbered G,?_⟩
  rw [numbered_eval]
  exact failure_indecomposable hG

theorem passes_off_Q {c : Column} (hc : InColumn F c) (hne : c ≠ .Q) : Passes F := by
  by_contra hf
  exact hne ((column_partition F).unique hc (failure_column hf))

theorem column_alternative (h : DichotomyFor F) :
    (∀ c, InColumn F c → c ≠ .Q → Easy F) ∧
    ((Passes F ∧ Easy F) ∨
      (InColumn F .Q ∧ ¬Passes F ∧ Difficult F ∧
        ∃ G : Gadget F, ¬ PassesBase G.eval ∧
          Indecomposable (ordered G.eval) ∧ HardRestriction G)) := by
  refine ⟨fun _ hc hn => h.1 (passes_off_Q hc hn),?_⟩
  by_cases e : Passes F
  · exact .inl ⟨e,h.1 e⟩
  obtain ⟨hard,G,bad,r⟩ := h.2 e
  exact .inr ⟨failure_column e,e,hard,G,bad,failure_indecomposable bad,r⟩

end Holant.BinaryFactors
