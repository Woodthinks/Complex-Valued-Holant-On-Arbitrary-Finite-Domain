import Holant.MachineTerminalGaugeNonzero

/-! A sector compression vanishes exactly when the corresponding
projected physical vertex tensor vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Oracle.Chart.Weyl
open scoped Classical

variable {D C W K : Type} [Fintype D] [Fintype C] [Fintype W] [Field K]
  {I : W → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  (pin : (Σ v,I v) ≃ C × Bool) {A : C → Type} [∀ e,Fintype (A e)]
  (U : ∀ e,Matrix D (A e) K) (V : ∀ e,Matrix (A e) D K)

def projectedVertex (f : Input K D I) (v : W) : (I v → D) → K :=
  kron (fun i => incidenceRead pin U V v i * incidenceWrite pin U V v i) *ᵥ f v

omit [Fintype C] [Fintype W] in
theorem compressActive_zero_iff_projected (vu : ∀ e,V e * U e = 1)
    (f : Input K D I) (v : W) :
    compressActive pin U V f v = 0 ↔ projectedVertex pin U V f v = 0 := by
  have pair (i : I v) : incidenceWrite pin U V v i * incidenceRead pin U V v i = 1 := by
    unfold incidenceWrite incidenceRead
    split_ifs
    · rw [← Matrix.transpose_mul,vu,Matrix.transpose_one]
    · exact vu _
  constructor
  · intro zero
    unfold projectedVertex
    rw [← kron_mul,← Matrix.mulVec_mulVec]
    change kron (incidenceRead pin U V v) *ᵥ compressActive pin U V f v = 0
    rw [zero,Matrix.mulVec_zero]
  · intro zero
    have h := congrArg (fun z => kron (incidenceWrite pin U V v) *ᵥ z) zero
    rw [projectedVertex,Matrix.mulVec_mulVec,kron_mul] at h
    have eq : (fun i => incidenceWrite pin U V v i *
        (incidenceRead pin U V v i * incidenceWrite pin U V v i)) =
        incidenceWrite pin U V v := by
      funext i
      rw [← Matrix.mul_assoc,pair,Matrix.one_mul]
    rw [eq,Matrix.mulVec_zero] at h
    exact h

end Holant.Channel.Filtration.Physical
