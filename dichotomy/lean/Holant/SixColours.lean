import Holant.SixCompact
import Holant.SixNear
import Holant.SixCross

/-! A single finite colouring works for all placements using the same
state dimensions. The mixed exchange test is needed only within a colour. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Matrix Finset
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {n : ℕ} {a b c : Fin n → ℕ} {X Y Z : Type}



open Cook.Directed

theorem palette (X : Type) [Fintype X] (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i)) :
    ∃ (d : ℕ) (g : Columns X (Arms a b) → Fin d), ∀ U V, g U = g V →
      Passes (jointFlat (joined (U.valᴴ * V.val))) → Rectangular (U.valᴴ * V.val) :=
  colours X (s := {K | Passes (jointFlat (joined K)) → Rectangular K})
    (rectangular_near e f)

variable {C D : Type} [Fintype X]

theorem Rules.palette {R : Rules C D} (h : R.tests) (hp : R.powers) (P : Placement C D X)
    (e : ∀ i, Fin (a i)) (f : ∀ i, Fin (b i)) :
    ∃ (d : ℕ) (g : Columns X (Arms a b) → Fin d), ∀ U V, g U = g V →
      exchange a b U.val ∈ R.atPort (P.pair P) →
      exchange a b V.val ∈ R.atPort (P.pair P) → Rectangular (U.valᴴ * V.val) := by
  obtain ⟨d,g,hg⟩ := Six.palette X e f
  exact ⟨d,g,fun U V he hu hv => hg U V he
    (exchange_test h hp U.property V.property hu hv)⟩

end Holant.Six
