import Holant.MachineFuseInsert
import Holant.MachinePureProjective
import Holant.MachineFusePartial

/-!
# Copying all selected positions in a common ambient space

The same physical history supplies each controlled line register.
Multiplication of the corresponding ambient lines realizes the
simultaneous copy at every nonempty subset of slots.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History

open Matrix Channel Physical Cook.Directed Change Slot Slot.Hilbert
open scoped Kronecker
variable {C D X I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {h : History S} (H : Physical S) {P : Placement C D X}
  [Fintype X] [DecidableEq X] [Fintype I]

include H in
theorem Copies.neutral (h : History S) (P : Placement C D X) (I : Type) [Fintype I] :
    h.Copies P (fun _ : I => (1 : Op X)) := by
  have hw : h.Has (matrices P) (outer (1 : Op X)) := by
    rw [← Link.prepare,Matrix.one_kronecker_one,Matrix.one_mul,Matrix.conjTranspose_one,
      Matrix.mul_one]
    exact h.constant H (H.wire P)
  have g := (hw.pair H hw).smul (Fintype.card I : ℂ)
  simpa only [Copies,Register.control,Function.comp_apply,Finset.sum_const,Finset.card_univ,
    Nat.cast_smul_eq_nsmul] using g

variable [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {s : Finset I} {G : s → Type} [∀ i, Fintype (G i)] [∀ i, AddCommGroup (G i)]
  (U : ∀ i : s, Projective (T i) (G i))
  {V : Matrix X (Config T) ℂ}

include H in
theorem accumulate (hv : Vᴴ * V = 1)
    (hc : ∀ i : s, h.Copies P (fun l => Slot.action (chart V i.val) ((U i).U l)))
    (t : Finset s) :
    h.Copies P (partialFamily (fun i => (U i).U) V t) := by
  induction t using Finset.induction_on with
  | empty =>
    have e : partialFamily (fun i => (U i).U) V ∅ = fun _ => 1 := by
      funext
      simp [partialFamily]
    rw [e]
    exact Copies.neutral H h P _
  | @insert i t hi ih =>
    have g := Copies.insert H i (hc i) ih (Slot.Hilbert.skip _ _ t i hi)
    rw [show partialFamily (fun i => (U i).U) V (insert i t) =
      (fun z => Slot.action (chart V i.val) ((U i).U (z i)) *
        partialFamily (fun i => (U i).U) V t z)
      from funext (addition _ V hv t i hi)]
    exact g

include H in
theorem compound [Nonempty s] (hv : Vᴴ * V = 1)
    (hg : ∀ i : s, h.Has ((matrices P).pair (matrices P))
      (expand (lift (chart V i.val) ⊗ₖ lift (chart V i.val))
        (Register.control (U i).lineProjector (U i).lineProjector))) :
    h.Copies P (fun l => Slot.action (jointView V s) ((Projective.batch U).U l)) := by
  have hi := accumulate H U hv (fun i => (copied_iff _ _).mp (hg i)) Finset.univ
  have g : underlying (Finset.univ : Finset s) = s := by
    ext i
    simp [underlying]
  have eq : (fun l => Slot.action (jointView V s) ((Projective.batch U).U l)) =
      partialFamily (fun i => (U i).U) V Finset.univ := by
    funext l
    rw [partialFamily,ite_eq_left Finset.univ_nonempty,g,← all_action]
    apply congrArg (Slot.action _)
    apply congrArg kron
    funext i
    simp [fill,i.property]
  rwa [eq]

end Holant.Pauli.History
