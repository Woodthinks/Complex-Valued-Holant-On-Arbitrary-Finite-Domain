import Holant.ResidueRegisteredAggregate
import Holant.ClassicalControlledTriple
import Holant.ClassicalProbes

/-! Keep the physical sector register while tracing out the history
register. A maximal nonzero branch determines the entire positive
support on its sector. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h g : History S)
  {P : Placement C D X} (tag : h.J → g.J) (M : h.J → Op X)

def fiberMean (i : g.J) : Op X :=
  ∑ j ∈ Finset.univ.filter (fun j => tag j = i),(h.E j).trace • M j

include H in
theorem controls_fiberMean (read : Reads S h.P h.E g.P g.E tag) (gate : h.Controls P M) :
    g.Controls P (h.fiberMean g tag M) := by
  have both : h.Controls (g.P.pair P) (fun i => g.E (tag i) ⊗ₖ M i) :=
    Conditional.fiber H h.code.sectors read gate
  have last := ((Conditional.swap (g.P.pair P) h.P).move both).left
  have raw : (g.P.pair P).Allows S (∑ i,(h.E i).trace • (g.E (tag i) ⊗ₖ M i)) := by
    refine Eq.mp (congrArg ((g.P.pair P).Allows S) ?_) last
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [left,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodComm_apply,
      Prod.swap_prod_mk,Register.control,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
      smul_eq_mul,trace,Matrix.diag_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
  unfold Controls Register.control
  refine Eq.mp (congrArg ((g.P.pair P).Allows S) ?_) raw
  rw [← Finset.sum_fiberwise_of_maps_to (g := tag) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [fiberMean,Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [(Finset.mem_filter.mp hj).2]
  exact mul_left_comm _ _ _

include H in
theorem controls_maximal (read : Reads S h.P h.E g.P g.E tag) (gate : h.Controls P M)
    (pos : ∀ j,(M j).PosSemidef) (N : g.J → Op X)
    (fix : ∀ j,N (tag j) * M j = M j)
    (seen : ∀ i,∃ j,tag j = i ∧ ∃ c : ℂ,c ≠ 0 ∧ M j = c • N i) :
    g.Controls P N := by
  have positive (i : g.J) (j : h.J) (_ : j ∈ Finset.univ.filter (fun j => tag j = i)) :
      ((h.E j).trace • M j).PosSemidef := (pos j).smul (h.code.sectors.strict j).le
  have available := controls_fiberMean H h g tag M read gate
  have psum (i : g.J) : (h.fiberMean g tag M i).PosSemidef :=
    Matrix.posSemidef_sum _ (positive i)
  have each (i : g.J) : powerAt (psum i) 0 = N i := by
    obtain ⟨j,hj,c,hc,hM⟩ := seen i
    refine UniformCenter.sum_support_of_hit _ (positive i) ?_
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩) (mul_ne_zero (h.code.sectors.strict j).ne' hc) ?_ (psum i)
    · intro u hu
      rw [← (Finset.mem_filter.mp hu).2,Matrix.mul_smul,fix]
    · rw [hM,smul_smul]
  rw [← funext each]
  exact controls_power H g P _ psum available 0

end Holant.Pauli.History
