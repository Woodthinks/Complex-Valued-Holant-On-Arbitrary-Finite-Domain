import Holant.ClassicalHistoryControl
import Holant.ClassicalInside

/-! A positive physical test on an isometrically embedded filtered
register supplies the matched test on the intrinsic prefix support. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y A B : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  (H : Physical S) (h : History S) (P : Placement C D X) (Q : Placement C D Y)
  (U : Matrix X A ℂ) (V : Matrix Y B ℂ)

include H in
/-- The positive branch test descends through two independent isometric
support inclusions and preserves the nonzero scalar returned by Pass. -/
theorem matched_of_embedded (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {R : Op (A × B)} (positive : R.PosSemidef) (live : R ≠ 0)
    (available : h.Has (P.pair Q) (expand (U ⊗ₖ V) R)) :
    ∃ c : ℂ, c ≠ 0 ∧ Matched (c • R) := by
  have iso : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have embeddedLive : expand (U ⊗ₖ V) R ≠ 0 := by
    intro zero
    apply live
    have pulled := congrArg (expand (U ⊗ₖ V)ᴴ) zero
    rw [expand_pull iso] at pulled
    simpa [Channel.expand] using pulled
  obtain ⟨c,hc,N,eq⟩ := available.pass H (expand_pos _ positive) embeddedLive
  have embedded : N.rho = expand (U ⊗ₖ V) (c • R) := by
    rw [expand_scalar]
    exact eq
  obtain ⟨M,eqM,_⟩ := Inside.restricted N hu hv embedded
  exact ⟨c,hc,⟨M,eqM⟩⟩

end Holant.Pauli.History
