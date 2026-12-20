import Holant.ClassicalControlledTriple
import Holant.ClassicalHistoryGram

/-! The Gram and filter operations in a registration window can be
performed simultaneously on all branches of one history. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display MatchedSpace Mixing Register
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (Q : Placement C D Y)

include H in
theorem controls_coupled {M : h.J → Op X} (available : h.Controls P M)
    (hermitian : ∀ j,(M j)ᴴ = M j) :
    h.Controls (Physical.matrices P) (fun j => paired (M j) (M j)) := by
  have reversed := controls_reverse h P P (controls_pair H h available available)
  have eq : (fun j => paired (M j) (M j)) =
      (fun j => Register.reverseLast (M j ⊗ₖ M j)) := by
    funext j
    rw [paired,hermitian,← reverse_pair]
  exact eq ▸ reversed

include H in
theorem controls_gram {R : h.J → Op (X × Y)} (available : h.Controls (P.pair Q) R)
    (hermitian : ∀ j,(R j).IsHermitian) :
    h.Controls (Physical.matrices P) (fun j => network (R j) * (network (R j))ᴴ) := by
  have clasp := controls_clasp H h available available
  have identity : (P.pair P.dual).Allows S 1 := Placement.allows_one H.identity H.ports
  have wire := controls_constant H h (P.pair P) identity.turn
  have result := controls_reverse h P P (controls_mul h clasp wire)
  have eq : (fun j => network (R j) * (network (R j))ᴴ) =
      (fun j => Register.reverseLast (Filtration.ReplayOp.clasp (R j) (R j) * shuffle (1 : Op (X × X)))) := by
    funext j
    have e := wire_overlap (hermitian j) (Matrix.conjTranspose_one (n := Y) (α := ℂ))
    simp only [paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one,
      Matrix.one_mul,Matrix.mul_one] at e
    rw [e,undo_shuffle,← clasp_eq]
  exact eq ▸ result

include H in
theorem controls_filtered {R : h.J → Op (X × Y)} {M : h.J → Op X}
    (available : h.Controls (P.pair Q) R) (positive : ∀ j,(R j).IsHermitian)
    (filter : h.Controls P M) (hermitian : ∀ j,(M j)ᴴ = M j) :
    h.Controls (Physical.matrices P) (fun j => History.filtered (R j) (M j)) := by
  have pair := controls_coupled H h P filter hermitian
  have gram := controls_gram H h P Q available positive
  have result := controls_mul h (controls_mul h pair gram) (controls_adjoint H h (Physical.matrices P) pair)
  simpa only [History.filtered,Channel.expand] using result

include H in
/-- Use the supported inverse root of every branch marginal, then take
the support of the corresponding filtered Gram in one physical gate. -/
theorem controls_normalized_filter (R : h.J → Op (X × Y))
    (positive : ∀ j,(R j).PosSemidef) (available : h.Controls (P.pair Q) R) :
    let inverse (j : h.J) := powerAt (Channel.left_pos (positive j)) (-(1/2))
    h.Controls (Physical.matrices P) (fun j =>
      powerAt (History.positivity (R j) (inverse j)) 0) := by
  let marginal (j : h.J) := Channel.left (R j)
  let inverse (j : h.J) := powerAt (Channel.left_pos (positive j)) (-(1/2))
  have readMarginal : h.Controls P marginal := controls_left h available
  have readInverse : h.Controls P inverse := controls_power H h P marginal
    (fun j => Channel.left_pos (positive j)) readMarginal (-(1/2))
  have hermitian (j : h.J) : (inverse j)ᴴ = inverse j :=
    (powerAt_pos (Channel.left_pos (positive j)) (-(1/2))).isHermitian.eq
  have filtered := controls_filtered H h P Q available (fun j => (positive j).isHermitian)
    readInverse hermitian
  exact controls_power H h (Physical.matrices P) (fun j => History.filtered (R j) (inverse j))
    (fun j => History.positivity (R j) (inverse j)) filtered 0

include H in
/-- Normalize each branch first, so nonzero proportional descriptions
of a window give the very same filtered support. -/
theorem controls_trace_normalized_filter (R : h.J → Op (X × Y))
    (positive : ∀ j,(R j).PosSemidef) (available : h.Controls (P.pair Q) R) :
    let normalized := fun j => (Matrix.trace (R j))⁻¹ • R j
    let normalizedPositive : ∀ j,(normalized j).PosSemidef := fun j =>
      (positive j).smul (inv_nonneg.mpr (positive j).trace_nonneg)
    let inverse := fun j => powerAt (Channel.left_pos (normalizedPositive j)) (-(1/2))
    h.Controls (Physical.matrices P) (fun j =>
      powerAt (History.positivity (normalized j) (inverse j)) 0) := by
  let normalized := fun j => (Matrix.trace (R j))⁻¹ • R j
  have normalizedPositive (j : h.J) : (normalized j).PosSemidef :=
    (positive j).smul (inv_nonneg.mpr (positive j).trace_nonneg)
  have gate : h.Controls (P.pair Q) normalized :=
    History.normalize_branches H h R positive available
  exact controls_normalized_filter H h P Q normalized normalizedPositive gate

end Holant.Pauli.History
