import Holant.SixSplit
import Holant.SixMix
import Holant.ClassicalPhysical
import Holant.MatchedCompression

/-! Positive tests follow from ordinary diagrams with six copies
before any holomorphic closure has been taken. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

open Finset Filter
namespace Rules
variable {R : Rules C D} {P : Placement C D X} {Q : Placement C D Y}
    [Fintype X] [Fintype Y] {M : Op (X × Y)}

theorem matched (h : R.tests) (hp : R.powers)
    (hm : M ∈ R.atPort (P.pair Q)) (hv : M.PosSemidef)
    (ht : Matrix.trace M = 1) : Matched M := by
  obtain ⟨V,rfl⟩ := exists_choi hv
  obtain ⟨m,n,A,B,W,c,he⟩ := normalized_criterion V ht
  have hw : Matrix.trace (choi W) = 1 := c.trace.trans ht
  have : Nonempty (Fin m) := by
    by_contra! h0
    simp [Matrix.trace] at hw
  apply he.mpr
  apply projection_of_power_test c.active
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact active_test h hp c hm k hk

theorem positive (h : R.tests) (hp : R.powers) (hs : R.scales)
    (hm : M ∈ R.atPort (P.pair Q)) : Pauli.Reader.Pass M := by
  intro hv hz
  have ht : 0 < Matrix.trace M :=
    lt_of_le_of_ne hv.trace_nonneg (Ne.symm (mt hv.trace_eq_zero_iff.mp hz))
  refine ⟨_,inv_ne_zero ht.ne',matched h hp (hs hm _) (hv.smul (inv_nonneg.mpr ht.le)) ?_⟩
  rw [Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']

theorem mixed_positive (h : R.tests) (hm : M ∈ R.mix.atPort (P.pair Q)) :
    Pauli.Reader.Pass M :=
  positive (R.mix_tests h) R.mix_powers R.mix_scales hm

theorem passes_of_scale {a : ℂ} (ha : a ≠ 0) (h : Passes (a • M)) : Passes M := by
  have hl : left (a • M) = a • left M := by ext; simp [left,mul_sum]
  have hr : right (a • M) = a • right M := by ext; simp [right,mul_sum]
  rw [passes_iff,hl,hr,Matrix.smul_kronecker,Matrix.kronecker_smul] at h
  simp only [Matrix.smul_mul,Matrix.mul_smul] at h
  rw [passes_iff]
  exact smul_right_injective _ ha (smul_right_injective _ ha (smul_right_injective _ ha h))

theorem passes_of_positive (h : Pauli.Reader.Pass M) (hv : M.PosSemidef) : Passes M := by
  by_cases hz : M = 0
  · subst M; intro x y i j; simp
  obtain ⟨a,ha,hb⟩ := h hv hz
  exact passes_of_scale ha hb.passes

theorem tests_given [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
    {A : Bundle C} {S : Set (Gate A D)} (H : Pauli.Physical S) :
    (given H.identity H.ports H.adjoint).tests := by
  intro I J _ _ P Q M h
  apply passes_of_positive _ (Matrix.posSemidef_self_mul_conjTranspose M)
  exact H.positive P Q ((given H.identity H.ports H.adjoint).mul h
    ((given H.identity H.ports H.adjoint).adj h))

end Rules
end Holant.Six
