import Holant.MachineNormalMenus

/-! A fixed threshold can cover the widths and extension orders needed
by the residue evaluator in addition to the normalization conditions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular
open Channel.Filtration

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
  {good : Instance F → ℕ → Prop}

omit [Fintype D] [DecidableEq D] in
theorem Sparse.above (h : Sparse good) (N : ℕ) : Sparse (fun G p => good G p ∧ N < p) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b.plus (.const (N+1)),fun G hG => ?_⟩
  obtain ⟨s,hs,h⟩ := hb G hG
  refine ⟨s ∪ Finset.range (N+1),?_ ,fun p hp hp' => ?_⟩
  · apply (Finset.card_union_le _ _).trans
    rw [Finset.card_range]
    exact (Nat.add_le_add_right hs _).trans (by simpa using b.le_plus (.const (N+1)) G.size)
  · have hm := Finset.notMem_union.mp hp'
    exact ⟨h p hp hm.1, Nat.lt_of_succ_le (Nat.le_of_not_lt (fun hl => hm.2 (Finset.mem_range.mpr hl)))⟩

variable [Nonempty D]
  {normal : (G : Instance F) → (k : Type) → [Field k] → Physical.Input k D (ports G) → Prop}

theorem UniformNormalMenus.easy_above (M : UniformNormalMenus F normal) (T : Integral.Model F)
    (solver : LP.Solver) (H : Many.Whole F) (N : ℕ)
    (evaluate : OnLiveWhen T (fun G p => NormalizesLive T normal G p ∧ N < p) (fun d => ¬d.PortProduct)) :
    Easy F :=
  OnLive.easy solver evaluate.onLive_of_nonProduct H ((M.sparse T H).above N)

end Holant.Oracle.Modular
