import Holant.ChannelFlagSpin

/-!
# Pullback of a replay system by a family of physical unitaries

All placements use the same incidence frames, including under
reordering, tensoring, and reversing wires.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Channel.Filtration.ReplayOp
open Matrix Finset Controlled Pauli Pauli.Center Pauli.MatchedSpace
open scoped Classical Kronecker ComplexOrder MatrixOrder
open Cook.Directed

namespace Spin
variable {X Y C D : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {W : C → View ℂ D} (P : Placement C D X) (Q : Placement C D Y)
    (hw : ∀ c,(W c).Isometry) (T : Replay.System C D)

include hw in
theorem isometry : (induced W P).Isometry := by
  ext i j
  rw [induced_inv,Matrix.conjTranspose_apply,induced_val,star_prod]
  refine prod_congr rfl fun c _ => ?_
  rw [star_prod]
  refine prod_congr rfl fun t _ => ?_
  have h : (W c).g.inv = (W c).g.valᴴ := hw c
  simp only [Fiber.entry,h,Matrix.conjTranspose_apply]
  cases P.sign c t <;> simp

theorem singleton [Subsingleton X] (G : View ℂ X) (A : Op ℂ X) :
    conj G.g A = A := by
  have e : G.g.val * A = A * G.g.val := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact sum_congr rfl fun t _ => by rw [Subsingleton.elim t i,Subsingleton.elim j i,mul_comm]
  rw [conj,e,Matrix.mul_assoc,G.g.val_inv,Matrix.mul_one]

variable (W) {P Q}
theorem order {e : X ≃ Y} (he : Placement.Order P Q e) (A : Op ℂ Y) :
    conj (induced W P).g (A.submatrix e e) =
      (conj (induced W Q).g A).submatrix e e := by
  cases subsingleton_or_nontrivial D with
  | inl hs =>
    have : Subsingleton X := P.basis.symm.injective.subsingleton
    have : Subsingleton Y := Q.basis.symm.injective.subsingleton
    rw [singleton,singleton]
  | inr =>
    rw [induced_order W he]
    simp only [conj,View.pull,Matrix.submatrix_mul_equiv]

def has (T : Replay.System C D) (W : C → View ℂ D) {X : Type} (P : Placement C D X) (A : Op ℂ X) : Prop :=
  ∀ (f : Fintype X) (d : DecidableEq X), letI := f; letI := d; T.Has P (conj (induced W P).g A)

theorem has_iff (T : Replay.System C D) (W : C → View ℂ D) {A : Op ℂ X} : has T W P A ↔ T.Has P (conj (induced W P).g A) := by
  constructor
  · exact fun h => h inferInstance inferInstance
  intro h
  let F := ‹Fintype X›
  let E := ‹DecidableEq X›
  intro f d
  cases Subsingleton.elim f F
  cases Subsingleton.elim d E
  exact h

def system (W : C → View ℂ D) (hw : ∀ c,(W c).Isometry)
    (T : Replay.System C D) : Replay.System C D where
  Good := T.Good
  Has := has T W
  one := by
    intro X i P
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [has_iff,conj,Matrix.mul_one,Units.val_inv]
    exact T.one _
  pair := by
    intro X Y P Q A B h k
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    let _ : Fintype Y := Fintype.ofEquiv _ Q.basis
    rw [has_iff] at h k ⊢
    rw [induced_pair,View.product]
    exact T.pair h k
  mul := by
    intro X i P A B h k
    rw [has_iff] at h k ⊢
    rw [Controlled.conj_mul]
    exact T.mul h k
  move := by
    intro X Y P Q e A he h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    let _ : Fintype Y := Fintype.ofEquiv _ Q.basis
    rw [has_iff] at h ⊢
    rw [order W he]
    exact T.move he h
  transpose := by
    intro X P A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [has_iff] at h ⊢
    rw [induced_dual,View.adjoint]
    exact T.transpose h
  left := by
    intro X Y i P Q A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [has_iff,induced_pair] at h
    rw [has_iff]
    change T.Has P (conj (induced W P).g (trR A))
    rw [View.closeRight _ (induced W Q)]
    exact T.left h
  sum := by
    intro X I i P A h
    let _ : Fintype X := Fintype.ofEquiv _ P.basis
    rw [has_iff]
    simp only [conj,Matrix.mul_sum,Matrix.sum_mul]
    exact T.sum fun j => (has_iff T W).mp (h j)
  support := by
    intro X i j P A B ha hr hs h
    rw [has_iff] at h ⊢
    have g := isometry P hw
    exact T.support (g.psd ha) (regular_change _ hr) (g.supp hs) h
  center := by
    intro X Y i j d z P Q M c h t
    rw [has_iff,induced_pair] at h
    rw [has_iff]
    obtain ⟨N,hc,he,hp,_⟩ := shift_cut (isometry P hw) (isometry Q hw) M c
    obtain ⟨l,hl⟩ := hp t
    rw [← hl]
    exact T.center hc (by rwa [he]) l
  exchange := by
    intro X Y i j d z P Q M c h
    rw [has_iff,induced_pair] at h ⊢
    obtain ⟨N,hc,he,_,hp⟩ := shift_cut (isometry P hw) (isometry Q hw) M c
    rw [← hp]
    exact T.exchange hc (by rwa [he])

theorem system_iff {A : Op ℂ X} :
    (system W hw T).Has P A ↔ T.Has P (conj (induced W P).g A) := has_iff T W

end Spin
end Holant.Channel.Filtration.ReplayOp
