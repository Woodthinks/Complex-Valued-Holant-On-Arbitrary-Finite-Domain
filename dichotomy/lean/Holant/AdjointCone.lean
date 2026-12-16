import Holant.Cone
import Holant.Synchronous

/-! The conjugate label belongs to the scalar-saturated Zariski closure of
ordinary cut diagrams. The dual boundary keeps the order of the cut pins. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Invariant
open Gauge Interpolation _root_.Holant.Directed

variable {D : Type} [Fintype D] [DecidableEq D] {T : Four D}

def cutTable (T : Four D) (s : CutIndex) : Four D := fun x => cut T s (Pi.single x 1)

theorem cutTable_formula (T : Four D) (s : CutIndex) (y : Port → D) :
    cutTable T s y =
      ∑ x : Words (Option (Fin s.1)) D,
        if merge (x none) (shuffle s.2 x none) = y then
          ∏ i, T (merge (x (some i)) (shuffle s.2 x (some i))) else 0 := by
  simp only [cutTable,cut,LinearMap.coe_mk,AddHom.coe_mk,close_marked,Pi.single_apply,
    ite_mul,one_mul,zero_mul]

theorem adjoint_single (T : Four D) (x : Port → D) :
    adjoint T (Pi.single x 1) = star (T x) := by
  change hsPair _ _ = _
  simp [hsPair,Pi.single_apply]

theorem conjugate_in_cone (ht : Balanced T) : star T ∈ cone (Set.range (cutTable T)) := by
  apply mem_cone_of_powers
  intro n
  let L : ((Fin n → Four D) → ℂ) →ₗ[ℂ] ((Fin n → Port → D) → ℂ) :=
    { toFun := fun f y => f (fun i => Pi.single (y i) 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : L (fun R : Fin n → Four D => ∏ j, adjoint T (R j)) ∈
      (Submodule.span ℂ (Set.range (fun s : CutIndex => fun R : Fin n → Four D =>
        ∏ j, cut T s (R j)))).map L :=
    ⟨_,joint_span ht,rfl⟩
  rw [Submodule.map_span,← Set.range_comp] at hv
  have e : L (fun R : Fin n → Four D => ∏ j, adjoint T (R j)) = Interpolation.power n (star T) := by
    funext y
    simp only [L,LinearMap.coe_mk,AddHom.coe_mk,adjoint_single,Interpolation.power,Pi.star_apply]
  rw [e] at hv
  rw [layer,← Set.range_comp]
  exact hv

theorem conjugate_identity (ht : Balanced T) (f : MvPolynomial (Port → D) ℂ)
    (h : ∀ s : CutIndex, ∀ a : ℂ, MvPolynomial.eval (a • cutTable T s) f = 0) :
    MvPolynomial.eval (star T) f = 0 := by
  apply conjugate_in_cone ht f
  rintro _ ⟨a,_,⟨s,rfl⟩,rfl⟩
  exact h s a

end Holant.Invariant
