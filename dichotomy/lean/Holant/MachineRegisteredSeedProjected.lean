import Holant.MachineRegisteredSeedMinimal
import Holant.MachineRegisteredSeedDescent

/-! Exact descent of the finite projector test. The same lifted witness
certifies the projector and its underlying matrix letter. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J Ω : Type} [Field J] [Field Ω] (θ : J →+* Ω)
  {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  (f : (∀ i,D i) → J) (j : I) (free : I → Prop)
  (hj : free j)
  (units : ∀ i,free i → (Fintype.card (D i) : Ω) ≠ 0)
  (lines : LineDescents θ (θ ∘ f) free)
  (words : LineWords (θ ∘ f) j free)

include hj units lines words

theorem projected_iff (P : Matrix (D j × D j) (D j × D j) J) :
    Projected f j free P ↔ Projected (θ ∘ f) j free (P.map θ) := by
  constructor
  · rintro ⟨A,R,detected,inv,rfl⟩
    refine ⟨A.map θ,R.map θ,detected_lift θ f j free hj units lines words detected,?_,
      projector_lift θ A R⟩
    rw [← Matrix.map_mul,inv]
    exact map_one (θ.mapMatrix (m := D j))
  · rintro ⟨A,R,detected,inv,eq⟩
    obtain ⟨U,c,nz,scale,hit⟩ := detected_down θ f j free hj units lines words detected
    obtain ⟨V,left,dual⟩ := descended_inverse θ inv nz scale
    refine ⟨U,V,hit,left,?_⟩
    have mapped : P.map θ = (projector U V).map θ := by
      rw [eq,projector_lift,scale,dual,projector_scale A R nz]
    exact Matrix.ext fun x y => θ.injective
      (congrArg (fun M : Matrix (D j × D j) (D j × D j) Ω => M x y) mapped)

theorem projected_down {M : Matrix (D j × D j) (D j × D j) Ω}
    (hit : Projected (θ ∘ f) j free M) :
    ∃ P : Matrix (D j × D j) (D j × D j) J,P.map θ = M ∧ Projected f j free P := by
  obtain ⟨A,R,seen,inv,rfl⟩ := hit
  obtain ⟨V,P,pair,eq⟩ := lines j hj A seen
  have same : V = R := left_inv_eq_right_inv pair (mul_eq_one_comm.mp inv)
  subst V
  exact ⟨P,eq,(projected_iff θ f j free hj units lines words P).mpr ⟨A,R,seen,inv,eq⟩⟩

end Holant.Oracle.Chart.Seed
