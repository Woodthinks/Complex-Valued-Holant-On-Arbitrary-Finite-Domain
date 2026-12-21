import Framework.Detectable

/-! The nonpairing and indecomposability tests are finite unions and finite intersections of nonvanishing minors. Any projective witness descends to its original tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Tests
open Interpolation Structure

variable {k : ℕ} {D : Type}

theorem minor (s : Finset (Fin k)) :
    Detectable (fun f : Tensor D k => ∃ x y, f x*f y≠f (mix s x y)*f (mix s y x)) := by
  apply Detectable.some
  intro x
  apply Detectable.some
  exact fun y => Detectable.of_difference ((Regular.var x).mul (Regular.var y))
    ((Regular.var _).mul (Regular.var _))

theorem nonsplit (s : Finset (Fin k)) :
    Detectable (fun f : Tensor D k => ¬Splits f s) := by
  simp only [splits_iff_minors,MinorsVanish,not_forall]
  exact minor s

theorem indecomposable : Detectable (Indecomposable (D := D) (k := k)) := by
  unfold Indecomposable
  apply Detectable.nonzero.both
  apply Detectable.all
  intro s
  exact Detectable.imply fun _ => Detectable.imply fun _ => nonsplit s

theorem nonpairing (e : Even k) :
    Detectable (fun f : Tensor D k => f≠0 ∧ ¬Pairing f) := by
  apply Detectable.nonzero.both
  simp only [fun f => nonpairing_minor_iff (D := D) f e]
  apply Detectable.all
  intro p
  apply Detectable.imply
  intro _
  exact Detectable.some fun j => minor (Structure.block p j)

theorem scaled {f : Tensor D k} {s : Finset (Fin k)} (c : ℂ) (h : Splits f s) :
    Splits (c • f) s := by
  obtain ⟨g,t,u,v,w⟩ := h
  refine ⟨c • g,t,fun x y e => ?_,v,fun x => ?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,u x y e]
  simp only [Pi.smul_apply,w,smul_eq_mul,mul_assoc]

theorem reflect_indecomposable {f : Tensor D k} {c : ℂ} (h : Indecomposable (c • f)) :
    Indecomposable f :=
  ⟨fun e => h.1 (by rw [e,smul_zero]),fun s a b t => h.2 s a b (scaled c t)⟩

theorem reflect_nonpairing {f : Tensor D k} {c : ℂ} (h : c • f≠0 ∧ ¬Pairing (c • f)) :
    f≠0 ∧ ¬Pairing f := by
  refine ⟨fun e => h.1 (by rw [e,smul_zero]),?_⟩
  rintro ⟨a,p,b,t⟩
  apply h.2
  refine ⟨a,p,b,?_⟩
  rw [productAlong_iff_minors]
  exact fun j => (splits_iff_minors _ _).mp (scaled c (t.splits j))

end Holant.Framework.Tests
