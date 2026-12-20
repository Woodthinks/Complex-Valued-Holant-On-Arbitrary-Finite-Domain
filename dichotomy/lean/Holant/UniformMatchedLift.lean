import Holant.UniformShapeMap
import Holant.UniformLift
import Holant.MatchedCovers
import Holant.ManyUnpack

/-! A matched minimum-norm representative of one base suffices for the
lift promise on its arity-labelled graph. Only entries used at the
vertices of this base need to belong to the place. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Descent

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D} {k : ℕ}
  (G : Instance F) (bound : ∀ v, F.degree (G.graph.label v) ≤ k)

theorem passesLift_of_matched (R : Many.Representative G) (hR : R.val ≠ 0 → R.Matched) :
    PassesLift (reshape G bound) (Many.labels G) := by
  refine ⟨R.val, ?_, fun h => R.matched_iff.mp (hR h)⟩
  change R.val ∈ closure (Many.orbit (Many.Local.tensor (Many.ends G) (Many.labels G)))
  rw [← Many.as_tensor]
  exact R.limit

private theorem labels_algebraic (w : Fin G.vertices) (a : ports G w → D) :
    IsAlgebraic ℚ (Many.labels G w a) :=
  IsAlgebraic.algHom (Coordinates.subfield F).val (Algebra.IsAlgebraic.isAlgebraic
    (⟨Many.labels G w a, Coordinates.table_mem F _ a⟩ : Coordinates.subfield F))

variable {p : ℕ} {K J : Type} [Field K] [Field J] [CharP J p]
  (ι : K →+* J) (u : Place J) {t : Physical.Input K D (ports G)}
  (ha : ∀ w a, Many.labels G w a ∈ u.A)
  (hr : ∀ w a, u.reduce ⟨Many.labels G w a, ha w a⟩ = ι (t w a))

include ι u ha hr in
theorem admissible_of_matched (R : Many.Representative G) (hR : R.val ≠ 0 → R.Matched) :
    Admissible (reshape G bound) p (inputsEquiv G bound K t) :=
  admissible_of_lift ι u (fun w a => ⟨Many.labels G w a, ha w a⟩)
    (labels_algebraic G) hr (passesLift_of_matched G bound R hR)

include ι u ha hr in
theorem admissible_of_directed [Nonempty D] (pass : Directed.Passes F) :
    Admissible (reshape G bound) p (inputsEquiv G bound K t) := by
  obtain ⟨R⟩ := Many.representative_exists G
  exact admissible_of_matched G bound ι u ha hr R (Many.matched_of_directed pass G R)

end Holant.Oracle.Modular.UniformResidue
