import Holant.MachineTerminalIntegralBlock

/-! A reciprocal change of each local coordinate preserves whether the
entire compressed vertex tensor is zero. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]
  {A B : I → Type} [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
  [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]

omit [(i : I) → DecidableEq (A i)] in
theorem kron_mulVec_ne_zero_iff (U : ∀ i,Matrix (A i) (B i) k)
    (V : ∀ i,Matrix (B i) (A i) k) (inverse : ∀ i,V i * U i = 1)
    (f : (∀ i,B i) → k) : kron U *ᵥ f ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro nonzero zero
    subst f
    exact nonzero (Matrix.mulVec_zero _)
  · intro nonzero zero
    apply nonzero
    have h := congrArg (fun g => kron V *ᵥ g) zero
    rw [Matrix.mulVec_mulVec,kron_mul,show (fun i => V i * U i) =
      (fun i => (1 : Matrix (B i) (B i) k)) from funext inverse,kron_one,
      Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact h

omit [(i : I) → DecidableEq (A i)] in
theorem scaled_kron_mulVec_ne_zero_iff (U : ∀ i,Matrix (A i) (B i) k)
    (V : ∀ i,Matrix (B i) (A i) k) (inverse : ∀ i,V i * U i = 1)
    (c : k) (nonzero : c ≠ 0) (f : (∀ i,B i) → k) :
    c • (kron U *ᵥ f) ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro h zero
    subst f
    apply h
    simp
  · intro h zero
    apply (kron_mulVec_ne_zero_iff U V inverse f).mpr h
    exact (smul_eq_zero.mp zero).resolve_left nonzero

end Holant.Oracle.Chart.Weyl

namespace Holant.Oracle.Chart.Transfer.Scalar
open Descent

variable {k I : Type} [Field k] {ν : Place k}

/-- If a residue tensor has a nonzero coefficient, its complex source
has a nonzero coefficient at the same index. -/
theorem function_source_ne_zero {f : I → ℂ} {g : I → k}
    (along : ∀ i,Scalar ν (f i) (g i)) (live : g ≠ 0) : f ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i,g i ≠ 0 := by
    by_contra h
    apply live
    funext i
    exact not_not.mp (fun nz => h ⟨i,nz⟩)
  intro zero
  exact (along i).source_ne hi (congrFun zero i)

end Holant.Oracle.Chart.Transfer.Scalar
