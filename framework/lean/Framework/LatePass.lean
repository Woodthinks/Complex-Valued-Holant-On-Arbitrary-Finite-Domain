import Framework.Silent

/-! Both languages pass the test for every boundary size, including the exceptional arity four. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots Structure BinaryFactors
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

variable [Nonempty D]

omit [DecidableEq I] in
theorem limits (p q : ℂ) :
    Directed.PassesBase (p • (base (S := S) a.u : Four D)+q • base (S := S) a.v) := by
  rw [Invariant.passes_of_values (a.vanished p q)]
  apply Directed.PassesBase.smul
  apply passes_pairing
  have t : Factored (base (S := S) a.v : Four D) :=
    factor_product (fun (_ : Port) d => S.U d a.v)
  exact (t.rename Directed.order.symm).pairing ⟨2,rfl⟩

omit [DecidableEq I] in
theorem old_pass (ok : Integral S) (n : ℕ) : Directed.Passes (a.lang ok n false) :=
  passes_off_Q (a.background ok n) (by decide)

theorem new_pass (ok : Integral S) {n : ℕ} (hn : 4 ≤ n) :
    Directed.Passes (a.lang ok n true) := by
  intro G
  by_cases k : G.eval=0
  · rw [k]
    apply passes_pairing
    apply (pairing_four_iff _).mpr
    exact ⟨{0,1},by decide,(splits_iff_minors _ _).mpr (fun _ _ => rfl)⟩
  by_cases h : unresolved G.graph (a.lang ok n true).table a
  · obtain ⟨p,q,e⟩ := extremes (a.allows ok n) h
      ((show Fintype.card Port=4 by decide).le.trans hn)
    rw [show G.eval=_ from e]
    exact a.limits _ _
  obtain ⟨T,e⟩ := resolved (a.allows ok n) (by omega) h k
  rw [← show T.eval=G.eval from e]
  exact a.old_pass ok n T

end Holant.Framework.Late.Axis
