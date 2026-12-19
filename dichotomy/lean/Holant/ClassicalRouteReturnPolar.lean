import Holant.ClassicalRouteToralReturn
import Holant.ClassicalFinitePolar
import Holant.SharedReturns

/-! Physical return gates can be compressed to their occupied space.
The unitary polar factor of an invertible compressed return is still
allowed and respects every Hermitian operator commuting with the
original return. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

namespace Assembly.returns

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : Placement C D X}
  {U : Matrix X Y ℂ} {T : Op X} {M : Op Y}

omit [DecidableEq D] [Nonempty D] [DecidableEq X] [DecidableEq Y] in
theorem compress (h : P.Allows S T) (hl : U * Uᴴ * T = T) (hr : T * (U * Uᴴ) = T) :
    Uᴴ * T * U ∈ returns P S U := by
  change P.Allows S (Channel.expand U (Uᴴ * T * U))
  rw [Channel.expand,← Matrix.mul_assoc U (Uᴴ * T),← Matrix.mul_assoc U Uᴴ,hl,Matrix.mul_assoc,hr]
  exact h

theorem polar (H : Pauli.Physical S) (hU : Uᴴ * U = 1)
    (hM : M ∈ returns P S U) (hn : IsUnit M) : (FiniteForm.polar M hn).val ∈ returns P S U := by
  change M * (root (Mᴴ * M))⁻¹ ∈ returns P S U
  apply returns.mul hU hM
  have hp := FiniteForm.gram_pos M hn
  rw [← powerAt_inv_root hp]
  have ht : Mᴴ ∈ returns P S U := by
    change P.Allows S (Channel.expand U Mᴴ)
    rw [← expand_star]
    exact Placement.Allows.adjoint hM H.adjoint
  exact returns.power H hU (returns.mul hU ht hM) hp.posSemidef _

end Assembly.returns

namespace FiniteForm

variable {X : Type} [Fintype X] [DecidableEq X] {M T : Op X}

theorem polar_commutes (hM : IsUnit M) (hT : T.IsHermitian) (h : Commute M T) :
    Commute (polar M hM).val T := by
  have hs : Commute Mᴴ T := by
    change Commute (star M) T
    exact commute_star_comm.mpr (by rw [Matrix.star_eq_conjTranspose,hT.eq]; exact h)
  have hp := gram_pos M hM
  have hg : Commute (Mᴴ * M) T := hs.mul_left h
  have hk : Commute (powerAt hp.posSemidef (-(1 / 2))) T :=
    powerAt_intertwine _ _ hg.eq _
  change Commute (M * (root (Mᴴ * M))⁻¹) T
  rw [← powerAt_inv_root hp]
  exact h.mul_left hk

end FiniteForm
end Holant.Pauli
