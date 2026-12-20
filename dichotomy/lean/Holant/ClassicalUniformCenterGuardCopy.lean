import Holant.ClassicalUniformCenterGuard
import Holant.ClassicalUniformCenterLineCopy
import Holant.ClassicalUniformCenterOuter

/-! If the guarded weave yields each selected line span up to a
nonzero scalar, one supported power and one wire reversal produce the
exact common copy gate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {I : h.J → Type} [∀ j,Fintype (I j)] [∀ j,DecidableEq (I j)]
  (line : ∀ j,I j → Op (X × X)) (sector : h.J → Op (X × X))
  (M : h.J → Op ((X × X) × (X × X)))

include H in
theorem controls_guarded_weave_copy
    (centerPositive : ∀ j,(M j).PosSemidef)
    (centerGate : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sectorGate : h.Controls (Physical.matrices P) sector)
    (sectorHermitian : ∀ j,(sector j)ᴴ = sector j)
    (lineSectors : ∀ j,Sectors (line j)) (lineTrace : ∀ j i,Matrix.trace (line j i) = 1)
    (rankOne : ∀ j i,∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      line j i = c • Matrix.vecMulVec v (star v))
    (scale : h.J → ℂ) (scaleLive : ∀ j,scale j ≠ 0)
    (matched : ∀ j,Channel.paired (sector j) (sector j) * lineWeave (M j) *
      Channel.paired (sector j) (sector j) = scale j • ∑ i,Channel.outer (line j i)) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P))
      (fun j => Register.control (line j) (line j)) := by
  let W (j : h.J) := Channel.paired (sector j) (sector j) * lineWeave (M j) *
    Channel.paired (sector j) (sector j)
  have gate : h.Controls (Physical.matrices (Physical.matrices P)) W :=
    controls_guarded_lineWeave H h P M sector centerGate sectorGate sectorHermitian
  have positive (j : h.J) : (W j).PosSemidef := by
    have woven : (lineWeave (M j)).PosSemidef := (centerPositive j).submatrix _
    have guard := woven.conjTranspose_mul_mul_same (Channel.paired (sector j) (sector j))
    simpa only [Channel.paired_star,sectorHermitian] using guard
  have supportGate := controls_power H h (Physical.matrices (Physical.matrices P)) W positive gate 0
  have support (j : h.J) : powerAt (positive j) 0 = ∑ i,Channel.outer (line j i) := by
    let Q := ∑ i,Channel.outer (line j i)
    have qpos : Q.PosSemidef := (lineSectors j).outer_span_positive (lineTrace j)
    have qidem : Q * Q = Q := (lineSectors j).outer_span_idempotent (lineTrace j)
    have scalarPos : (scale j • Q).PosSemidef := (matched j) ▸ positive j
    have same : powerAt (positive j) 0 = powerAt scalarPos 0 :=
      History.power_eq _ _ (matched j) 0
    have qsupport : SupportOf Q Q := ⟨qpos.isHermitian.eq,qidem,fun _ zero => zero⟩
    exact same.trans ((Pauli.powerAt_zero_smul qpos (scaleLive j) scalarPos).trans
      (qsupport.eq_powerAt qpos).symm)
  have lineGate : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => ∑ i,Channel.outer (line j i)) := by
    have eq : (fun j => powerAt (positive j) 0) = (fun j => ∑ i,Channel.outer (line j i)) := funext support
    exact eq ▸ supportGate
  exact controls_copy_from_line_span h P line rankOne lineGate

end Holant.Pauli.History
