import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Initial projections of transports

The projections of arbitrary walks commute. The proof only needs
closure under composition and adjoint and the partial isometry law.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Transport
open LinearMap Module
open scoped RealInnerProductSpace

variable {C : Type} (E : C → Type) [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]

structure System where
  route : ∀ {a b : C}, (E a →ₗ[ℝ] E b) → Prop
  rev : ∀ {a b} {T : E a →ₗ[ℝ] E b}, route T → route (adjoint T)
  chain : ∀ {a b c} {T : E a →ₗ[ℝ] E b} {U : E b →ₗ[ℝ] E c},
    route U → route T → route (U ∘ₗ T)
  partial_isometry : ∀ {a b} {T : E a →ₗ[ℝ] E b}, route T →
    ∀ x, T (adjoint T (T x)) = T x

namespace System
variable {E} (S : System E) {a b c : C}

def Projection (P : E a →ₗ[ℝ] E a) :=
  S.route P ∧ adjoint P = P ∧ ∀ x, P (P x) = P x

variable {S} {P Q : E a →ₗ[ℝ] E a} {T : E a →ₗ[ℝ] E b}

theorem initial (h : S.route T) : S.Projection (adjoint T ∘ₗ T) := by
  refine ⟨S.chain (S.rev h) h,by simp only [adjoint_comp,adjoint_adjoint],fun x => ?_⟩
  simp only [comp_apply,S.partial_isometry h]

theorem final (h : S.route T) : S.Projection (T ∘ₗ adjoint T) := by
  simpa only [adjoint_adjoint] using initial (S.rev h)

theorem Projection.symmetric (h : S.Projection P) : P.IsSymmetric := by
  intro x y
  exact (congrArg (fun z => ⟪z x,y⟫) h.2.1.symm).trans (adjoint_inner_left P y x)

theorem Projection.mul (h : S.Projection P) (g : S.Projection Q) (x : E a) :
    P (Q (P (Q x))) = P (Q x) := by
  have d := S.partial_isometry (S.chain h.1 g.1) x
  simpa only [adjoint_comp,h.2.1,g.2.1,comp_apply,h.2.2,g.2.2] using d

theorem Projection.preserve (h : S.Projection P) (g : S.Projection Q) (x : E a) :
    P (Q (P x)) = Q (P x) := by
  let z := P (Q (P x)) - Q (P x)
  have hz : P z = 0 := by simp only [z,map_sub,h.2.2,sub_self]
  have hq : Q z = 0 := by simp only [z,map_sub,g.mul h,g.2.2,sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪P (Q (P x)) - Q (P x),z⟫ = 0
  rw [inner_sub_left,h.symmetric _ z,g.symmetric _ z,hz,hq]
  simp

theorem Projection.commute (h : S.Projection P) (g : S.Projection Q) : Commute P Q := by
  have eq : P ∘ₗ (Q ∘ₗ P) = Q ∘ₗ P := LinearMap.ext (h.preserve g)
  have e := congrArg (fun u => adjoint u) eq
  simp only [adjoint_comp,h.2.1,g.2.1,LinearMap.comp_assoc] at e
  exact e.symm.trans eq

theorem pullback {Q : E b →ₗ[ℝ] E b} (h : S.route T) (g : S.Projection Q) :
    S.Projection (adjoint T ∘ₗ Q ∘ₗ T) := by
  have e : adjoint (Q ∘ₗ T) ∘ₗ (Q ∘ₗ T) = adjoint T ∘ₗ Q ∘ₗ T := by
    ext x
    simp only [adjoint_comp,g.2.1,comp_apply,g.2.2]
  rw [← e]
  exact initial (S.chain g.1 h)

end System
end Holant.Transport
