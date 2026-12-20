import Holant.MachineRegisteredSeedProduct
import Holant.MachineRegisteredSeedColumn

/-! A projective letter at each participating position is enough to
descend the entire equality, including its scalar. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {J Ω : Type} [Field J] [Field Ω] (θ : J →+* Ω)
  {I : Type} [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

abbrev LineDescents (g : (∀ i,D i) → Ω) (free : I → Prop) : Prop :=
  ∀ i,free i → ∀ A,Detected g i free A →
    ∃ R,∃ Q : Matrix (D i × D i) (D i × D i) J,R * A = 1 ∧ Q.map θ = projector A R

abbrev LineWords (g : (∀ i,D i) → Ω) (j : I) (free : I → Prop) : Prop :=
  1 < Fintype.card (D j) → ∀ s,Minimal g j free s → ∀ A,Detected g j free A →
    ∃ B : ∀ i,Matrix (D i) (D i) Ω,
      (∀ i,i ∉ s → B i = 1) ∧ (∀ i,i ∈ s → Detected g i free (B i)) ∧
      Weyl.kron (Function.update (fun i => (1 : Matrix (D i) (D i) Ω)) j A) *ᵥ g =
        Weyl.kron B *ᵥ g

variable [∀ i,Nonempty (D i)]
  (f : (∀ i,D i) → J) (j : I) (free : I → Prop)
  (hj : free j)
  (units : ∀ i,free i → (Fintype.card (D i) : Ω) ≠ 0)
  (lines : LineDescents θ (θ ∘ f) free)
  (words : LineWords (θ ∘ f) j free)

include units lines in
theorem letter_scale (h : free j) {A : Matrix (D j) (D j) Ω}
    (hit : Detected (θ ∘ f) j free A) :
    ∃ (A₀ : Matrix (D j) (D j) J) (c : Ω),c ≠ 0 ∧ A₀.map θ = c • A := by
  obtain ⟨R,Q,inv,shown⟩ := lines j h A hit
  exact column_scale θ (units j h) inv shown

include units lines in
theorem word_scale {s : Finset I} (loc : ∀ i,i ∈ s → free i)
    {B : ∀ i,Matrix (D i) (D i) Ω}
    (away : ∀ i,i ∉ s → B i = 1) (seen : ∀ i,i ∈ s → Detected (θ ∘ f) i free (B i)) :
    ∃ (C : ∀ i,Matrix (D i) (D i) J) (b : Ω),b ≠ 0 ∧ (∀ i,i ∉ s → C i = 1) ∧
      θ ∘ (Weyl.kron C *ᵥ f) = b • (Weyl.kron B *ᵥ (θ ∘ f)) := by
  have one (i : I) : ∃ (C : Matrix (D i) (D i) J) (a : Ω),
      a ≠ 0 ∧ C.map θ = a • B i ∧ (i ∉ s → C = 1) := by
    by_cases h : i ∈ s
    · obtain ⟨C,a,nz,scaled⟩ := letter_scale θ f i free units lines (loc i h) (seen i h)
      exact ⟨C,a,nz,scaled,fun bad => (bad h).elim⟩
    · refine ⟨1,1,one_ne_zero,?_,fun _ => rfl⟩
      rw [one_smul,away i h]
      exact map_one (θ.mapMatrix (m := D i))
  choose C a nz scaled off using one
  exact ⟨C,∏ i,a i,Finset.prod_ne_zero_iff.mpr fun i _ => nz i,off,product_scale θ f C B a scaled⟩

include hj units lines words in
theorem descended_transport {s : Finset I} (dim : 1 < Fintype.card (D j))
    (minimal : Minimal (θ ∘ f) j free s)
    {A : Matrix (D j) (D j) Ω} (hit : Detected (θ ∘ f) j free A) :
    ∃ (A₀ : Matrix (D j) (D j) J) (c : Ω),
      c ≠ 0 ∧ A₀.map θ = c • A ∧ Transported f j s A₀ := by
  obtain ⟨B,off,seen,equal⟩ := words dim s minimal A hit
  obtain ⟨C,b,hb,identity,rhs⟩ := word_scale θ f free units lines
    (fun i hi => (minimal.1 i hi).2) off seen
  obtain ⟨U,a,ha,scale⟩ := letter_scale θ f j free units lines hj hit
  have lhs := single_scale θ f j scale
  rw [equal] at lhs
  obtain ⟨c,hc,balanced⟩ := common_scale θ ha hb lhs rhs
  have lift : (c • U).map θ = (θ c * a) • A := by
    ext i k
    have entry : θ (U i k) = a * A i k := congrArg (fun M : Matrix (D j) (D j) Ω => M i k) scale
    change θ (c * U i k) = θ c * a * A i k
    rw [map_mul,entry,mul_assoc]
  have live := mul_ne_zero ((map_ne_zero θ).mpr hc) ha
  refine ⟨c • U,θ c * a,live,lift,?_,C,identity,?_⟩
  · intro zero
    apply smul_ne_zero live hit.1
    rw [← lift,zero]
    ext
    simp
  · exact (single_smul f j U c).trans balanced

end Holant.Oracle.Chart.Seed
