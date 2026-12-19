import Holant.ChannelPersistence
import Holant.Spectrum
import Mathlib.LinearAlgebra.Trace

/-! A non-idempotent supported channel has powers whose ordered four-port
test fails and whose transfer passes the spectral nonvanishing test. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y K : Type} [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype K] {V : K → Matrix X Y ℂ}

private theorem trace_at (e : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X) :
    trace (matrixAt e P) = LinearMap.trace ℂ (Op X) P := by
  change trace (LinearMap.toMatrix' (e.conj P)) = _
  rw [← LinearMap.toMatrix_eq_toMatrix', ← LinearMap.trace_eq_matrix_trace,
    LinearMap.trace_conj']

private theorem matrixAt_pow (e : Op X ≃ₗ[ℂ] (X × X → ℂ)) (P : Op X →ₗ[ℂ] Op X)
    (n : ℕ) : matrixAt e (P ^ n) = matrixAt e P ^ n := by
  change LinearMap.toMatrixAlgEquiv' (e.conjRingEquiv (P ^ n)) =
    LinearMap.toMatrixAlgEquiv' (e.conjRingEquiv P) ^ n
  rw [map_pow, map_pow]

private theorem values_one [Nonempty X] (h : Supported V) : ∃ i, values h i = 1 := by
  let v := coordinates h.target (1 : Op X)
  have hv : v ≠ 0 := by
    intro he
    exact one_ne_zero ((coordinates h.target).injective (he.trans (map_zero _).symm))
  have fixed : model h *ᵥ v = v := by
    change model h *ᵥ coordinates h.target (1 : Op X) = _
    rw [model_mulVec, S_one h]
  have hs : (1 : ℂ) ∈ spectrum ℂ (model h) := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hz : u.val *ᵥ v = 0 := by
      rw [hu, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, fixed, sub_self]
    have hz' := congrArg (fun w => u.inv *ᵥ w) hz
    rw [Matrix.mulVec_mulVec, Units.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hz'
    exact hv hz'
  rw [(model_hermitian h).spectrum_eq_image_range] at hs
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hs
  exact ⟨i, Complex.ofReal_eq_one.mp hi⟩

private theorem trace_spectrum (h : Supported V) :
    Spectrum.HasTraceSpectrum (diagramMatrix (bend (linear V))) (fun i => (values h i : ℂ)) := by
  intro n
  rw [diagramMatrix_bend, ← matrixAt_pow, trace_at, ← trace_at (coordinates h.target), matrixAt_pow]
  change trace (model h ^ n) = _
  rw [model_power, spectral]
  let u := Unitary.toUnits (model_hermitian h).eigenvectorUnitary
  change trace ((↑u : Op (X × X)) * diagonal (fun i => (values h i : ℂ) ^ n) *
    (↑(u⁻¹) : Op (X × X))) = _
  rw [Matrix.trace_units_conj, Matrix.trace_diagonal]

/-- Every positive power of a non-idempotent supported channel has a
nonzero spectral trace test at every prescribed positive exponent. -/
theorem power_traceGap_ne_zero [Nonempty X] (h : Supported V) (hf : ¬IsProjection V)
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    Spectrum.traceGap (diagramMatrix (bend (linear V ^ n))) m ≠ 0 := by
  obtain ⟨i,hi⟩ := values_one h
  obtain ⟨j,hj⟩ := interior_of_not_projection h hf
  rw [diagramMatrix_bend, matrixAt_pow, ← diagramMatrix_bend]
  exact Spectrum.traceGap_channel_ne_zero (values h) (trace_spectrum h) (values_nonneg h)
    i j hi hj n m hn hm

/-- The same power can be chosen both to fail the ordered marginal split
and to have a nonzero trace test. -/
theorem simultaneous_power_witness [Nonempty X] (h : Supported V) (hf : ¬IsProjection V)
    {m : ℕ} (hm : 0 < m) (bound : ℕ) :
    ∃ n > bound, Directed.Reflected (bend (linear V ^ n)) ∧
      Directed.Balanced (bend (linear V ^ n)) ∧
      ¬Marginal.Pass (Marginal.split (bend (linear V ^ n))) ∧
      Spectrum.traceGap (diagramMatrix (bend (linear V ^ n))) m ≠ 0 := by
  obtain ⟨n,hn,hr,hb,ht⟩ := failing_power h hf bound
  exact ⟨n,hn,hr,hb,ht,power_traceGap_ne_zero h hf n m (Nat.zero_lt_of_lt hn) hm⟩

end Holant.Channel
