import Holant.MatchedWeights

/-!
# Idempotence is equivalent to matched form

This is the finite-dimensional equivalence for a normalized Choi matrix on
the supports of its marginals. In particular, an unmatched state on those
supports forces failure of the ordinary test on the explicitly constructed
four-port tensors of all sufficiently large channel powers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open Corners Filter

variable [DecidableEq X] [DecidableEq Y]
variable {V : K → Matrix X Y ℂ} {W : L → Matrix X Y ℂ}

omit [Fintype X] [DecidableEq X] in
theorem contraction_unit (R : Op (X × Y)) (x i : X) (a b : Y) :
    contraction R (Matrix.single a b 1) x i = R (x,a) (i,b) := by
  simp [contraction, Matrix.single_apply,ite_and,mul_ite]

omit [Fintype X] [DecidableEq X] in
theorem choi_ext (h : ∀ B, applyK V B = applyK W B) : choi V = choi W := by
  ext ⟨x,a⟩ ⟨i,b⟩
  rw [← contraction_unit (choi V) x i a b, ← contraction_unit (choi W) x i a b, contraction_choi, contraction_choi, h]

omit [DecidableEq Y] in
theorem sigma_adjoint_trace (V : K → Matrix X Y ℂ) : trace (sigma (adj V)) = trace (choi V) := by
  rw [sigma, ← right_choi, Matrix.trace_transpose, right_trace]

/-- The reverse implication. Its proof constructs normalized block weights,
matched orthonormal frames and the Kraus representation of the same state. -/
theorem matched_of_projection (h : Supported V) (ht : trace (choi V) = 1)
    (hs : IsProjection V) : Matched (choi V) := by
  obtain ⟨s,hs'⟩ := fixed_atomic h.adjoint
  obtain ⟨J,⟨C⟩⟩ := chart_of_atomic hs'
  let p := C.distribution h.source ((sigma_adjoint_trace V).trans ht)
  let F := (Chart.forward h C).chooseFibers h.target
  let G := C.chooseFibers h.source
  exact ⟨assemble h C p F G, choi_ext (assembled_transfer h C p F G hs)⟩

theorem matched_iff_projection (h : Supported V) (ht : trace (choi V) = 1) :
    Matched (choi V) ↔ IsProjection V :=
  ⟨projection_of_matched h,matched_of_projection h ht⟩

theorem matched_of_power_test [Nonempty X] (h : Supported V) (ht : trace (choi V) = 1)
    (hp : ∀ᶠ n in atTop, Marginal.Pass (Marginal.split (bend (linear V ^ n)))) :
    Matched (choi V) :=
  matched_of_projection h ht (projection_of_power_test h hp)

theorem matched_of_power_base [Nonempty X] (h : Supported V) (ht : trace (choi V) = 1)
    (hp : ∀ᶠ n in atTop, Directed.PassesBase (bend (linear V ^ n))) :
    Matched (choi V) := by
  apply matched_of_power_test h ht
  filter_upwards [hp] with n hn
  have hz : bend (linear V ^ n) ≠ 0 := by
    intro e
    let i : X := Classical.ofNonempty
    have hu := power_bend_unital h n i i
    simp [e] at hu
  exact Directed.raw_split (hn _ (Gauge.mem_closure _) (power_bend_balanced V n) hz)

theorem unmatched_failure [Nonempty X] (h : Supported V) (ht : trace (choi V) = 1)
    (hf : ¬Matched (choi V)) :
    ∀ᶠ n in atTop, ¬Directed.PassesBase (bend (linear V ^ n)) := by
  filter_upwards [eventual_failure h (mt (matched_of_projection h ht) hf)] with n hn
  have hz : bend (linear V ^ n) ≠ 0 := by
    intro e
    let i : X := Classical.ofNonempty
    have hu := power_bend_unital h n i i
    simp [e] at hu
  exact Directed.base_failure (power_bend_balanced V n) hz hn

end Holant.Channel