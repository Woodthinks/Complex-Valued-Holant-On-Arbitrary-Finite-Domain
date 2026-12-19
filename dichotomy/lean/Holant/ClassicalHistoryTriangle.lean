import Holant.ClassicalHistoryGram

/-!
# The triangle circuit under a recorded history

The derived gates at a fixed history are closed under the typed
returns operations. The ambient multiplication tensor can therefore
be read on any supported family of projections.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Mixing Physical Triangle

variable {C D X Y I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype I]
  (h : History S) (H : Physical S) (P : Placement C D X)

omit [DecidableEq X] in
theorem tag_finite (t : Tag (fun _ : Bool => X) Y) : Finite Y := by
  induction t with
  | atom _ => infer_instance
  | pair _ _ h k => infer_instance

def returns : TypedReturns (fun _ : Bool => X) where
  gates a := {M | h.Has (Placement.fold (ends P) a) M}
  one := h.one H _
  mul _ hm _ hn := Has.mul hm hn
  adj _ hm := Has.adjoint hm H
  pair := by
    intro U V a b M hm N hn
    let _ := tag_finite a
    let _ := tag_finite b
    let _ := Fintype.ofFinite U
    let _ := Fintype.ofFinite V
    exact Has.pair hm H hn
  trace _ hm := Has.left hm
  order e _ hm := Has.move hm (Placement.arrange _ e)

include H in
theorem triangle (E : I → Op (X × X))
    (hg : h.Has ((matrices P).pair (matrices P)) (Register.control E E)) :
    h.Has (((matrices P).pair (matrices P)).pair (matrices P))
      (Reader.cube E (fun i j k => trace (cell E i j k * state X))) := by
  let Γ := h.returns H P
  have hw : wire X ∈ Γ.gates (operator X) := h.constant H (H.wire P)
  have hp : Register.control E E ∈ Γ.gates ((operator X).pair (operator X)) := hg
  have ht := dual_control (wire_pair hw (wire_reverse hw)) hp
  have hc := close_control (pair_control (pair_control hp ht) hp) (state_mem hw)
  simp only [Fintype.sum_prod_type] at hc
  unfold Reader.cube Reader.controlled
  rw [Fintype.sum_prod_type]
  exact hc

variable {W : Matrix X Y ℂ} [Fintype Y] [DecidableEq Y]
  {E : I → Op Y}

omit [DecidableEq X] [Fintype X] [DecidableEq Y] in
theorem cube_expand (W : Matrix X Y ℂ) (E : I → Op Y) (f : I → I → I → ℂ) :
    Reader.cube (fun i => expand W (E i)) f =
      expand ((W ⊗ₖ W) ⊗ₖ W) (Reader.cube E f) := by
  simp only [Reader.cube,Reader.controlled,expand_sum,expand_scalar,Register.pairLabels,expand_pair]

include H in
theorem comparisons (hw : Wᴴ * W = 1) (e : Register.Resolution E) (f : I → I → I → ℂ)
    (hg : h.Has ((P.pair P).pair P) (Reader.cube (fun i => expand W (E i)) f)) :
    Reader.Pass (Reader.cube E f) ∧ Reader.Pass (Reader.controlled E E (Reader.comparison E f)) := by
  let F := fun i => expand W (E i)
  have hr : (W ⊗ₖ W)ᴴ * (W ⊗ₖ W) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hw,Matrix.one_kronecker_one]
  have ht : ((W ⊗ₖ W) ⊗ₖ W)ᴴ * ((W ⊗ₖ W) ⊗ₖ W) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hr,hw,Matrix.one_kronecker_one]
  constructor
  · refine Conditional.corner_pass hr hw ?_
    rw [← cube_expand]
    exact hg.pass H
  let Γ := h.returns H P
  let a := tag X false
  have hi : Reader.cube F (fun i j k => f i k j) ∈ Γ.gates ((a.pair a).pair a) := by
    rw [Reader.cube_across]
    exact Γ.order (across_layout a a a) _ hg
  have hj : Reader.cube F (fun i j k => f j k i) ∈ Γ.gates ((a.pair a).pair a) := by
    rw [Reader.cube_swap (fun i j k => f i k j)]
    exact Γ.order (.parallel (.swap _ _) (.same _)) _ hi
  have hp := Γ.trace _ (Γ.mul _ hi _ hj)
  unfold F at hp
  rw [cube_expand,cube_expand,expand_mul ht,Reader.cube_mul e,← cube_expand,Reader.cube_trace] at hp
  simp only [expand_trace hw] at hp
  apply Conditional.corner_pass hw hw
  simp only [Reader.controlled,expand_sum,expand_scalar,expand_pair]
  exact Has.pass hp H

end History

end Holant.Pauli

