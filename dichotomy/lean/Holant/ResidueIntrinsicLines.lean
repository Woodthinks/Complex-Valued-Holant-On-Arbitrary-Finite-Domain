import Holant.ResidueIntrinsicRectangle

/-! Extreme dimensions and projective representatives. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} {α β : Type}

namespace Letters

variable (L) [∀ i,Nonempty (D i)]

omit [Fintype I] [DecidableEq I] in
theorem nonzero (i : I) (a : J i) : L.U i a ≠ 0 := by
  intro e
  have z := L.inverse i a
  rw [e,Matrix.mul_zero] at z
  exact zero_ne_one z

omit [Fintype I] [DecidableEq I] in
theorem line_of_one (hj : Fintype.card (D j) = 1) {A : EndAt D k j} :
    L.Line j A ↔ A ≠ 0 := by
  constructor
  · rintro ⟨u,c,hc,rfl⟩
    exact smul_ne_zero hc (L.nonzero j u)
  intro ne
  obtain ⟨e,he⟩ := Fintype.card_eq_one_iff.mp hj
  let _ : Subsingleton (D j) := ⟨fun a b => (he a).trans (he b).symm⟩
  let d := Classical.choice (inferInstance : Nonempty (D j))
  have eq : A = A d d • L.U j (L.id₀ j) := by
    rw [L.unit]
    ext a b
    rw [Subsingleton.elim a d,Subsingleton.elim b d,Matrix.smul_apply,
      Matrix.one_apply,ite_eq_left rfl,smul_eq_mul,mul_one]
  exact ⟨L.id₀ j,A d d,fun zero => ne (eq.trans (by rw [zero,zero_smul])),eq⟩

omit [Fintype I] [DecidableEq I] [∀ (i : I), Nonempty (D i)] in
theorem proper (fj : free j) (dim : 1 < Fintype.card (D j)) :
    ∃ a,¬ Scalar (L.U j a) := by
  obtain ⟨p,q,ne⟩ := Fintype.one_lt_card_iff.mp dim
  let M : EndAt D k j := Matrix.of fun _ _ => 1
  obtain ⟨r,eq⟩ := L.span j fj M
  by_contra! all
  have ev (a : J j) : L.U j a p q = 0 := by
    obtain ⟨c,e⟩ := all a
    rw [e,Matrix.smul_apply,Matrix.one_apply,ite_eq_right ne,smul_zero]
  have z := congrArg (fun A : EndAt D k j => A p q) eq
  simp only [M,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,ev,
    smul_zero,Finset.sum_const_zero] at z
  exact one_ne_zero z

omit [Fintype I] [DecidableEq I] [∀ (i : I), Nonempty (D i)] in
theorem member (i : I) (a : J i) : L.Line i (L.U i a) := ⟨a,1,one_ne_zero,(one_smul _ _).symm⟩

omit [Fintype I] [DecidableEq I] [∀ (i : I), Nonempty (D i)] in
theorem scale {A : EndAt D k j} {c : k} (hc : c ≠ 0) (a : L.Line j A) :
    L.Line j (c • A) := by
  obtain ⟨u,z,nz,rfl⟩ := a
  exact ⟨u,c*z,mul_ne_zero hc nz,smul_smul _ _ _⟩

omit [Fintype I] [DecidableEq I] [∀ (i : I), Nonempty (D i)] in
theorem inverse_exists {A : EndAt D k j} (a : L.Line j A) :
    ∃ R : EndAt D k j,R * A = 1 := by
  obtain ⟨u,z,nz,rfl⟩ := a
  refine ⟨z⁻¹ • L.V j u,?_⟩
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ nz,one_smul,L.inverse]

end Letters

end Holant.Oracle.Chart.Intrinsic
