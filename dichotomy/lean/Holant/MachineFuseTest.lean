import Holant.MachineFuseLift
import Holant.ClassicalLinked

/-!
# Testing the marginal in a physical history

The two line projections and one density test the trace of the
product of two actions. A common scalar depends only on the two
dimensions and is removed before taking the isometric corner.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Slot Slot.Hilbert
open scoped Kronecker ComplexOrder
variable {C D X A B I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I]
  (H : Physical S) {U : Matrix X (A × B) ℂ} (T : Projective A I)

include H in
theorem shifted (hu : Uᴴ * U = 1)
    (hg : h.Copies P (fun i => Slot.action U (T.U i)))
    {W : Op X} (hw : h.Has P W) (R : Op A)
    (seen : ∀ M : Op A, trace (W * Slot.action U M) = trace (R * M)) :
    T.DensityTest R := by
  classical
  let Γ := h.returns H P
  let a := operator X
  let E := fun i => expand (lift U) (T.lineProjector i)
  have hp : Register.control E E ∈ Γ.gates (a.pair a) := by
    simp only [E,line_formula]
    exact hg.scale _
  have hd : W ∈ Γ.gates (tag X false) := hw
  have hc := Triangle.close_control (Triangle.pair_control hp hp)
    (Link.state_mem hd (h.constant H (H.wire P)))
  have eq (i j : I) : trace ((E i ⊗ₖ E j) * Link.state W) =
      normalizer A B ^ 2 * (T.weight R (i+j) : ℂ) := by
    unfold E
    rw [line_formula,line_formula,Matrix.smul_kronecker,Matrix.kronecker_smul,
      smul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Link.value,Slot.action_mul hu,
      seen,T.shifted,pow_two]
  have ha : h.Has ((matrices P).pair (matrices P)) (normalizer A B ^ 2 •
      Reader.controlled E E (fun i j => T.weight R (i+j))) := by
    simp only [Triangle.together,eq,Fintype.sum_prod_type] at hc
    unfold Reader.controlled
    simp only [Finset.smul_sum,smul_smul]
    exact hc
  have he := ha.smul (normalizer A B ^ 2)⁻¹
  rw [inv_smul_smul₀ (pow_ne_zero 2 normalizer_live)] at he
  have t : Reader.Pass (Reader.controlled T.lineProjector T.lineProjector
      (fun i j => T.weight R (i+j))) := by
    apply Conditional.corner_pass (Slot.Hilbert.iso hu) (Slot.Hilbert.iso hu)
    simp only [Reader.controlled,expand_sum,expand_scalar,expand_pair]
    exact he.pass H
  exact T.lineReader.tested T.lineReader (fun _ => rfl) (fun _ => rfl)
    (fun i j => T.weight R (i+j)) (fun _ _ => Complex.normSq_nonneg _) t

end Holant.Pauli.History
