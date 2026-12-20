import Compatibility.LinearProgramming.Encoding

/-! Adapting a rational TM2 solver at the input and output boundaries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Compatibility
open Oracle Oracle.LP LocalDrafts.TraversalCompletion.RationalLP

variable (f : Codec.Input → Option (List ℚ))
  (response : ∀ d : Codec.Input, Codec.Response d.val (f d))
  (support : ∀ (d : Codec.Input) (xs : List ℚ), f d = some xs →
    ∀ j, 0 < Codec.point d.val xs j ↔ Codec.Positive d.val j)

def solve (d : LP.System) : Option (Fin d.cols → ℚ) :=
  (f (convert d)).map (Codec.point (convert d).val)

include response support in
theorem correct (d : LP.System) : d.Correct (solve f d) := by
  have h := response (convert d)
  unfold solve
  cases e : f (convert d) with
  | none =>
    rw [e,Codec.Response] at h
    exact fun ⟨x,hx⟩ => h ⟨x,(feasible d x).mpr hx⟩
  | some xs =>
    rw [e,Codec.Response] at h
    exact ⟨(feasible d _).mp h.2,fun j => (support _ _ e j).trans (active d j)⟩

include response in
theorem output_bytes (d : LP.System) : Codec.outputEncoding.encode (f (convert d)) =
    result (solve f d) := by
  have h := response (convert d)
  unfold solve
  cases e : f (convert d) with
  | none => rfl
  | some xs =>
    rw [e,Codec.Response] at h
    exact point_bytes d xs h.1

def implement (w : Complexity.BinaryCompose.Computes Codec.inputEncoding Codec.outputEncoding f)
    (response : ∀ d : Codec.Input, Codec.Response d.val (f d))
    (support : ∀ (d : Codec.Input) (xs : List ℚ), f d = some xs →
      ∀ j, 0 < Codec.point d.val xs j ↔ Codec.Positive d.val j) : LP.Solver where
  solve := solve f
  correct := correct f response support
  run := by
    intro ε ok
    have h := (builds (ε := ε) (ok := ok) w).pullback convert
    change Builds ε ok (fun d => Codec.inputEncoding.encode (convert d))
      (fun d => Codec.outputEncoding.encode (f (convert d))) at h
    rw [funext input_bytes,funext (output_bytes f response)] at h
    exact h
  numerator := numerator
  denominator := denominator

end Holant.Compatibility
