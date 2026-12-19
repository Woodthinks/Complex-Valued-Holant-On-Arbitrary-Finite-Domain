import Holant.SixSpan

/-! The three-bundle identity is a linear test on synchronized moments. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

def Reads (f : V → ℂ) := ∃ F : (Probe V → ℂ) →ₗ[ℂ] ℂ, ∀ x, F (moment x) = f x

theorem Reads.sum {I : Type} [Fintype I] {f : V → I → ℂ}
    (h : ∀ i, Reads (fun x => f x i)) : Reads (fun x => ∑ i, f x i) := by
  unfold Reads at h
  choose F hF using h
  exact ⟨∑ i, F i,fun x => by simp only [LinearMap.sum_apply,hF]⟩

theorem Reads.triple (a b c d e g : V →ₗ[ℂ] ℂ) :
    Reads (fun x => a x * star (b x) * (c x * star (d x)) * (e x * star (g x))) :=
  ⟨LinearMap.proj (![a,c,e],![b,d,g]),fun x => by
    change moment x (![a,c,e],![b,d,g]) = _
    simp [moment,Fin.prod_univ_three]⟩

theorem Has.equal (h : Has S x) {f g : V → ℂ} (hf : Reads f) (hg : Reads g)
    (he : ∀ y ∈ S, f y = g y) : f x = g x := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact sub_eq_zero.mp <| by
    rw [← hF,← hG,← LinearMap.sub_apply]
    apply h.test
    intro y hy
    rw [LinearMap.sub_apply,hF,hG,he y hy,sub_self]

section
open Marginal
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def coord (a : A) (b : B) (c : C) : Tensor A B C →ₗ[ℂ] ℂ :=
  { toFun := fun x => x a b c
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem Has.pass {U : Set (Tensor A B C)} {t : Tensor A B C}
    (h : Has U t) (hu : ∀ f ∈ U, Pass f) : Pass t := by
  intro y z v w
  refine h.equal (f := fun s => lhs s y z v w) (g := fun s => rhs s y z v w) ?_ ?_
    (fun f hf => hu _ hf y z v w)
  all_goals
    simp only [lhs,rhs,first,second,joint,sum_mul,mul_sum]
    iterate 7 (apply Reads.sum; intro)
    exact Reads.triple (coord _ _ _) (coord _ _ _) (coord _ _ _) (coord _ _ _)
      (coord _ _ _) (coord _ _ _)

end
end Holant.Six
