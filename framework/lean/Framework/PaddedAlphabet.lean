import Framework.Counterweights
import Framework.LayoutLabels

/-! Before padding, the algebraic and real coefficient statements include the identity and the nullary unit. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift
open Plans

open scoped ComplexConjugate
variable {D : Type} [DecidableEq D] (F : Alphabet D)

abbrev Tags (F : Alphabet D) := Option F.Label
abbrev arities (F : Alphabet D) (p : ℕ) := degree F.degree + blanks p F.degree
abbrev order (F : Alphabet D) := Fintype.equivFin (Tags F)

theorem raw_algebraic (i : Tags F) (x) : IsAlgebraic ℚ (raw F.table i x) := by
  rcases i with _|(_|j)
  · exact isAlgebraic_one
  · simp only [raw,Alphabet.table];split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  exact F.algebraic j x

theorem raw_real (h : ∀ i x, conj (F.entry i x)=F.entry i x) (i : Tags F) (x) :
    conj (raw F.table i x)=raw F.table i x := by
  rcases i with _|(_|j)
  · exact map_one _
  · simp only [raw,Alphabet.table];split
    · exact map_one _
    exact map_zero _
  exact h j x

theorem present [Nonempty D] (h : ∀ i, F.entry i≠0) (i : Tags F) : raw F.table i≠0 := by
  rcases i with _|(_|j)
  · intro t
    exact one_ne_zero (congrFun t (fun _ => Classical.arbitrary D) : (1:ℂ)=0)
  · intro t
    have k := congrFun t (fun _ => Classical.arbitrary D)
    simp [raw,Alphabet.table] at k
  exact h j

end Holant.Framework.OddLift
