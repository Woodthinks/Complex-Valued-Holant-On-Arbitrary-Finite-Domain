import Holant.SixTrace

/-! The normalized return matrix needs only two positive support powers.
The overlap formula works without a nonsingular marginal hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

namespace Rules
variable (R : Rules C D) {P : Placement C D X} {Q : Placement C D Y}

theorem dual_dual (P : Placement C D X) : P.dual.dual = P := by
  rcases P with ⟨b,s,e⟩
  unfold Placement.dual
  congr 1
  funext c p
  simp [Placement.exit]

theorem across_order (P : Placement C D X) (Q : Placement C D Y) (U : Placement C D Z) :
    ((P.pair Q).pair U).Order ((P.pair U).pair Q) (across X Y Z) :=
  ((assoc_order P Q U).seq ((same_order P).parallel (swap_order Q U))).seq
    (assoc_order P U Q).inverse

theorem network_closed [DecidableEq X] [Fintype X] [Fintype Y]
    {M N : Op (X × Y)} (hm : M ∈ R.atPort (P.pair Q))
    (hn : N ∈ R.atPort (P.pair Q)) :
    unshuffle (left (firstThird X M * lastTwo X N)) ∈ R.atPort (P.pair P.dual) := by
  exact R.unturn (R.trace (R.mul
    (R.move (across_order P P Q) (R.pair hm R.one))
    (R.move (assoc_order P P Q) (R.pair R.one hn))))

variable [Fintype X] [Fintype Y] [Fintype K] [DecidableEq X] [DecidableEq Y]
theorem transfer (h : R.powers) {V : K → Matrix X Y ℂ}
    (hv : choi V ∈ R.atPort (P.pair Q)) :
    returnMatrix V ∈ R.atPort (P.pair P.dual) := by
  have hx : sigma V ∈ R.atPort P := by
    rw [sigma,← left_choi]
    exact R.trace hv
  have hy : sigma (Channel.adj V) ∈ R.atPort Q.dual := by
    rw [sigma,← right_choi]
    exact R.trace (R.move (swap_order Q.dual P) (R.reverse hv))
  have hz : normalizer V ∈ R.atPort P := h _ hx _
  have hw : normalizer (Channel.adj V) ∈ R.atPort Q.dual := h _ hy _
  have hu : paired (normalizer V) (normalizer V) ∈ R.atPort (P.pair P.dual) := by
    rw [paired,normalizer_star,← reverse_pair]
    exact R.reverse (R.pair hz hz)
  have hb : ((1 : Op X) ⊗ₖ (normalizer (Channel.adj V))ᵀ) ∈ R.atPort (P.pair Q) := by
    have hh := R.reverse (P := P) (R.pair R.one hw)
    rwa [dual_dual,reverse_pair] at hh
  rw [return_formula,Matrix.mul_assoc,wire_overlap (choi_pos V).isHermitian
    (normalizer_star (Channel.adj V))]
  exact R.mul hu (R.network_closed hv (R.mul (R.mul hb hv) hb))

end Rules
end Holant.Six
