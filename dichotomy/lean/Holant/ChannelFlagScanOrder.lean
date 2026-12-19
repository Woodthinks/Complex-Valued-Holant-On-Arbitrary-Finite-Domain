import Holant.ChannelFlagScanInduced

/-!
# Invariance under placement orders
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

variable {P Q} {e : X ≃ Y}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem order_signs [Nontrivial D] (h : Placement.Order P Q e) :
    ∃ p : Match Q.bundle P.bundle,
      (∀ x, Q.basis.symm (e x) = Bundle.pull p (P.basis.symm x)) ∧
      (∀ c j, Q.sign c j = P.sign c (p c j)) := by
  obtain ⟨p,hp⟩ := h
  have hs {A : Bundle C} (s : ∀ c, A.port c → Bool) (v : State A D) :
      Cook.Directed.flip s v v = v := by
    funext c i; simp [Cook.Directed.flip]
  have hf (x : State P.bundle D) : Q.basis (Bundle.pull p x) = e (P.basis x) := by
    simpa only [Placement.view,hs] using hp x x
  refine ⟨p,fun x => ?_,fun c j => ?_⟩
  · exact Q.basis.symm_apply_eq.mpr (by rw [hf,Equiv.apply_symm_apply])
  obtain ⟨d,a,hn⟩ := exists_pair_ne D
  let x : State P.bundle D := fun _ _ => d
  let y : State P.bundle D := fun _ _ => a
  have hh := Q.basis.injective ((hp x y).trans (hf (Cook.Directed.flip P.sign x y)).symm)
  have he : (if Q.sign c j then a else d) = if P.sign c (p c j) then a else d :=
    congrFun (congrFun hh c) j
  cases h₁ : Q.sign c j <;> cases h₂ : P.sign c (p c j) <;>
    simp_all only [ite_true,ite_false,Bool.false_eq_true,Ne.symm hn]

theorem induced_order [Nontrivial D] (h : Placement.Order P Q e) :
    induced W P = (induced W Q).pull e := by
  obtain ⟨p,hx,hp⟩ := order_signs h
  apply View.ext
  · intro x y
    rw [View.pull_val,induced_val,induced_val,hx,hx]
    refine prod_congr rfl fun c _ => ?_
    simp only [hp]
    exact (Equiv.prod_comp (p c) (fun j =>
      Fiber.entry (W c).g (P.sign c j) (P.basis.symm x c j) (P.basis.symm y c j))).symm
  intro x
  rw [View.pull_w,induced_weight,induced_weight,hx]
  refine sum_congr rfl fun c _ => ?_
  simp only [hp]
  exact (Equiv.sum_comp (p c) (fun j =>
    signed (P.sign c j) ((W c).w (P.basis.symm x c j)))).symm

theorem At.order {v : Place K} {A : Op ℂ Y} (he : Placement.Order P Q e)
    (h : At v (induced W Q) A) : At v (induced W P) (A.submatrix e e) := by
  cases subsingleton_or_nontrivial D with
  | inl hs =>
    have : Subsingleton X := P.basis.symm.injective.subsingleton
    exact h.trivial e
  | inr =>
    rw [induced_order W he]
    exact h.pull e


end ReplayOp
end Holant.Channel.Filtration