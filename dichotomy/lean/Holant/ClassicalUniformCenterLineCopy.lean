import Holant.ClassicalUniformCenterLines
import Holant.ClassicalTerminalLineMarginal

/-! Reversing one matrix wire copies every rank-one projection in a
controlled line span, including the singleton identity line. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem reverse_outer_rankOne (v : X → ℂ) (c : ℂ) (real : star c = c) :
    Register.reverseLast (Channel.outer (c • Matrix.vecMulVec v (star v))) =
      (c • Matrix.vecMulVec v (star v)) ⊗ₖ (c • Matrix.vecMulVec v (star v)) := by
  ext ⟨a,b⟩ ⟨d,e⟩
  change (c * (v a * star (v e))) * star (c * (v d * star (v b))) =
    (c * (v a * star (v d))) * (c * (v b * star (v e)))
  simp only [star_mul',star_star,real]
  ring

omit [Fintype X] [DecidableEq X] in
theorem reverse_outer_lines {I : Type} [Fintype I] (Q : I → Op X)
    (rankOne : ∀ i,∃ (v : X → ℂ) (c : ℂ),star c = c ∧ Q i = c • Matrix.vecMulVec v (star v)) :
    Register.reverseLast (∑ i,Channel.outer (Q i)) = Register.control Q Q := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Register.reverseLast,Register.control,Matrix.of_apply,Matrix.sum_apply,
    Matrix.kronecker_apply]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨v,z,real,eq⟩ := rankOne i
  have h := reverse_outer_rankOne v z real
  rw [← eq] at h
  exact congrFun (congrFun h (a,b)) (c,d)

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional UniformCenter
open scoped Classical Kronecker

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {I : h.J → Type} [∀ j,Fintype (I j)]
  (Q : ∀ j,I j → Op (X × X))

omit [DecidableEq D] [Nonempty D] in
theorem controls_copy_from_line_span
    (rankOne : ∀ j i,∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      Q j i = c • Matrix.vecMulVec v (star v))
    (available : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => ∑ i,Channel.outer (Q j i))) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P))
      (fun j => Register.control (Q j) (Q j)) := by
  have copy := controls_reverse h (Physical.matrices P) (Physical.matrices P).dual available
  rw [Conditional.double_dual] at copy
  have eq : (fun j => Register.reverseLast (∑ i,Channel.outer (Q j i))) =
      (fun j => Register.control (Q j) (Q j)) := by
    funext j
    exact reverse_outer_lines (Q j) (rankOne j)
  rw [eq] at copy
  exact copy

end Holant.Pauli.History

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packetLine_rankOne (i : I) :
    ∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      packetLine U T i = c • Matrix.vecMulVec v (star v) := by
  refine ⟨pack (Slot.action U (T.U i)),History.normalizer A B,?_,?_⟩
  · simp [History.normalizer,star_mul,star_inv₀,Slot.Hilbert.real]
    ring
  · exact packetLine_formula U T i

end Holant.Pauli.Slot.Hilbert
