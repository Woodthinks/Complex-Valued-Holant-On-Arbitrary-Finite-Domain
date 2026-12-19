import Holant.ChannelFlagScanMove
import Holant.ChannelFlagSigned
import Holant.ChannelFlagAxis
import Holant.ClassicalReplay

/-!
# Filtrations on oriented boundaries
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical Kronecker

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

open Holant.Cook.Directed Bundle Holant.Pauli Holant.Descent
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (W : C → View K D) (P : Placement C D X) (Q : Placement C D Y)

def View.array {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (M : ∀ j, View K (X j)) : View K (∀ j, X j) :=
  ⟨Axes.together (fun j => (M j).g),fun x => ∑ j, (M j).w (x j)⟩

def View.orient (r : Bool) (G : View K X) : View K X :=
  ⟨face r G.g,turn r G.w⟩

def induced : View K X :=
  (View.array (X := fun c => P.bundle.port c → D) (fun c =>
    View.array (X := fun _ : P.bundle.port c => D)
      (fun j => (W c).orient (P.sign c j)))).pull P.basis.symm

theorem induced_val (x y : X) : (induced W P).g.val x y =
    ∏ c, ∏ j, Fiber.entry (W c).g (P.sign c j)
      (P.basis.symm x c j) (P.basis.symm y c j) := by
  simp only [← face_entry]
  rfl

theorem induced_inv (x y : X) : (induced W P).g.inv x y =
    ∏ c, ∏ j, Fiber.entry (W c).g (!P.sign c j)
      (P.basis.symm y c j) (P.basis.symm x c j) := by
  change (∏ c, ∏ j, (face (P.sign c j) (W c).g).inv
    (P.basis.symm x c j) (P.basis.symm y c j)) = _
  simp only [face_back]

theorem induced_weight (x : X) : (induced W P).w x =
    ∑ c, ∑ j, signed (P.sign c j) ((W c).w (P.basis.symm x c j)) := rfl

theorem induced_dual : induced W P.dual = (induced W P).dual := by
  apply View.ext
  · intro i j
    change (induced W P.dual).g.val i j = (induced W P).g.inv j i
    rw [induced_val,induced_inv]
    rfl
  intro i
  change (induced W P.dual).w i = - (induced W P).w i
  rw [induced_weight,induced_weight,← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  change signed (!P.sign c j) ((W c).w (P.basis.symm i c j)) = _
  cases P.sign c j <;> simp [signed]

theorem induced_pair : induced W (P.pair Q) = (induced W P).pair (induced W Q) := by
  apply View.ext
  · rintro ⟨i,j⟩ ⟨k,l⟩
    change (induced W (P.pair Q)).g.val _ _ = (induced W P).g.val i k * (induced W Q).g.val j l
    rw [induced_val,induced_val,induced_val,← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    exact Fintype.prod_sum_type (fun a : P.bundle.port c ⊕ Q.bundle.port c =>
      Fiber.entry (W c).g ((P.pair Q).sign c a)
        ((P.pair Q).basis.symm (i,j) c a) ((P.pair Q).basis.symm (k,l) c a))
  rintro ⟨i,j⟩
  change (induced W (P.pair Q)).w _ = (induced W P).w i + (induced W Q).w j
  rw [induced_weight,induced_weight,induced_weight,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  exact Fintype.sum_sum_type (fun a : P.bundle.port c ⊕ Q.bundle.port c =>
    signed ((P.pair Q).sign c a) ((W c).w ((P.pair Q).basis.symm (i,j) c a)))


end ReplayOp
end Holant.Channel.Filtration