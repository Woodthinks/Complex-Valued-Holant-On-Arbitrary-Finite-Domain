import Holant.MachineCutComplete
import Holant.MachineRegisterAnswer
import Holant.MachineRegisterDual

/-!
# Removing the dual from the input to the solver

A local normalized dual is only required over the ambient field.
The completeness of the line packets and the matrix-unit identity
give a normalized dual over the working field.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix
variable {K I : Type} [Field K]
  [Fintype I] [DecidableEq I] {D J : I → Type}
  [∀ i, Fintype (D i)]

def Tested (Q : ∀ i, J i → Matrix (D i × D i) (D i × D i) K)
    (v : (∀ i, D i) → K) : Prop :=
  ∃ g, ProductTest Q v g ∧ g ⬝ᵥ v = 1

theorem flip_cut {X J' : Type} [Fintype X] {P : J' → Matrix (X × X) (X × X) K} (h : Cut P) :
    Cut (opposite P) := by
  let e := Equiv.prodComm X X
  refine ⟨fun i => ?_,fun i j ne => ?_,fun i hi => ?_⟩
  · change (P i).submatrix e e * (P i).submatrix e e = _
    rw [Matrix.submatrix_mul_equiv,h.idem]
    rfl
  · change (P i).submatrix e e * (P j).submatrix e e = _
    rw [Matrix.submatrix_mul_equiv,h.orth i j ne]
    rfl
  apply h.live i
  exact Matrix.ext fun a b => congrFun (congrFun hi a.swap) b.swap

end Holant.Oracle.Chart.Weyl

namespace Holant.Quadratic.Mixed.WeylNetwork.Source
open Oracle Oracle.Chart Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {d w : ℕ} {S : Source K}

structure Certified (S : Source K) (d w : ℕ) (Ω : Type) [Field Ω] [Algebra K Ω] : Prop where
  width : ∀ e, Fintype.card (S.D e) ≤ d
  short : ∀ a, S.r a ≤ w
  size : ∀ e, Fintype.card (S.I e) = Fintype.card (S.D e) ^ 2
  cut : ∀ e, Cut (S.Q e)
  app : ∀ e, Applicable (Fintype.card (S.D e)) (S.change (algebraMap K Ω) e)
  tested : ∀ a, Tested (resolution S.p (S.change (algebraMap K Ω)) a)
    ((algebraMap K Ω) ∘ S.f a)
  live : ∀ a, S.scale a ≠ 0

theorem Certified.dual (h : S.Certified d w Ω) (a : Fin S.v) :
    ∃ g, ProductTest (resolution S.p (S.change (algebraMap K Ω)) a)
      ((algebraMap K Ω) ∘ S.f a) ((algebraMap K Ω) ∘ g) ∧ g ⬝ᵥ S.f a = 1 := by
  let Q := resolution S.p S.Q a
  have c (i) : Cut (Q i) := by
    unfold Q resolution
    dsimp only
    split
    · exact flip_cut (h.cut _)
    exact h.cut _
  have total (i) : ∑ j, Q i j = 1 := (c i).complete (by
    rw [Fintype.card_prod,← pow_two]
    exact h.size _)
  obtain ⟨b,z,hb⟩ := h.tested a
  have e : (fun i j => (Q i j).map (algebraMap K Ω)) =
      resolution S.p (S.change (algebraMap K Ω)) a := by
    funext i j
    simp only [Q,resolution]
    split <;> rfl
  have t := z
  rw [← e] at t
  obtain ⟨g,rfl⟩ := ProductTest.dual _ t hb (fun i => (c i).idem) total
  exact ⟨g,z,norm_reflect _ hb⟩

theorem Certified.fill (h : S.Certified d w Ω) :
    ∃ g, Valid { S with g := g } d w Ω := by
  choose g c e using h.dual
  exact ⟨g,h.width,h.short,h.size,h.cut,h.app,e,c,h.live⟩

end Holant.Quadratic.Mixed.WeylNetwork.Source
