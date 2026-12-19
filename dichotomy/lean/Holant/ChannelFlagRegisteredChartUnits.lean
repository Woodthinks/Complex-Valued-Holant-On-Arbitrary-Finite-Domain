import Holant.ChannelFlagRegisteredCharts
import Holant.ChannelFlagGaussUnits

/-! Avoiding one finite palette makes both directions of a registered
Weyl change of coordinates integral, including their conjugates. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl.AlgebraicChart

open Matrix
open scoped Classical

variable {D I k : Type} [Fintype D] [DecidableEq D] [Fintype I] [Field k] {d : ℕ}
  {Q : I → Matrix (D × D) (D × D) ℂ}

omit [Fintype I] in
theorem integral_entries (A : AlgebraicChart d Q) (ν : Descent.Place k) {M : Pauli.FiniteForm.Menu}
    (hA : ∀ i, pack A.U A.V A.P.val i ∈ M.values) (hν : ν.Avoids (M.values ∪ M.conjugate.values)) :
    (∀ i j, A.U i j ∈ ν.A ∧ star (A.U i j) ∈ ν.A) ∧
    (∀ i j, A.V i j ∈ ν.A ∧ star (A.V i j) ∈ ν.A) ∧
    ∀ i j, A.P.val i j ∈ ν.A ∧ star (A.P.val i j) ∈ ν.A := by
  have h (z : ℂ) (hz : z ∈ M.values) : z ∈ ν.A ∧ star z ∈ ν.A := by
    by_cases H : z = 0
    · simp [H]
    have h₀ := hν z (.inl hz) H
    have h₁ := hν (star z) (.inr (Set.mem_image_of_mem _ hz)) (star_ne_zero.mpr H)
    exact ⟨(ν.A.valuation_le_one_iff _).mp h₀.le,(ν.A.valuation_le_one_iff _).mp h₁.le⟩
  exact ⟨fun i j => h _ (hA (.inl (i,j))),fun i j => h _ (hA (.inr (.inl (i,j)))),
    fun i j => h _ (hA (.inr (.inr (i,j))))⟩

end Holant.Oracle.Chart.Weyl.AlgebraicChart
