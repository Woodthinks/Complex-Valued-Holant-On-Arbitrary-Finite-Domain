import Holant.MachineTerminalIntegralBlock
import Holant.ChannelFlagFactorLifts

/-! Recover integral registered and pure-pair factors from one live
entry of the matched physical block. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Rigid.Pieces
open Matrix Descent
open scoped Classical

variable {Ω J R : Type} [Field Ω] [Fintype J] [DecidableEq J]
  {X Y : J → Type} [∀ j,Fintype (X j)] [∀ j,Fintype (Y j)]
  (ν : Place Ω) (h : Data ν.A R X Y) (f : R → ℂ) (M : Matrices ℂ X Y)

omit [(j : J) → Fintype (X j)] [(j : J) → Fintype (Y j)] in
/-- The exact same integral tensor supplies the numerical registered
factor and every numerical pure matrix, with each pure factor nonzero. -/
theorem Factor.physical_block
    (factor : Factor ν.A.subtype h f M) (r : R) (x : ∀ j,X j) (y : ∀ j,Y j)
    (live : ν.reduce (h r x y) ≠ 0) :
    ∃ (g : R → ν.A) (N : Matrices ν.A X Y),
      (∀ r x y,ν.reduce (h r x y) = ν.reduce (g r) * ∏ j,(N j).map ν.reduce (y j) (x j)) ∧
      (∃ c : ℂ,c ≠ 0 ∧ ν.A.subtype ∘ g = c • f) ∧
      (∀ j,∃ c : ℂ,(N j).map ν.A.subtype = c • M j) ∧
      ∀ j,(N j).map ν.reduce ≠ 0 := by
  have units (z : ν.A) (nz : ν.reduce z ≠ 0) : IsUnit z := by
    rw [ν.A.valuation_eq_one_iff]
    exact (ν.unit_iff z).mp nz
  obtain ⟨g,N,eq,source,matrices⟩ := factor.integral ν.A.subtype_injective units live
  refine ⟨g,N,?_,source,matrices,?_⟩
  · intro r x y
    rw [eq]
    simp [product,map_mul,map_prod]
  · intro j zero
    apply live
    rw [eq]
    simp only [product,map_mul,map_prod]
    have hz : ν.reduce (N j (y j) (x j)) = 0 := congrFun (congrFun zero (y j)) (x j)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]

end Holant.Channel.Filtration.Rigid.Pieces
