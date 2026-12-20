import Holant.MachineRegisteredSeedAdmits
import Holant.MachineRegisteredSeedWitness

/-! A minimal witness over the larger field descends position by
position. Every nonminimal admissible set contains such a witness. -/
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

theorem admissible_iff (s : Finset I) (away : ∀ i,i ∈ s → i ≠ j ∧ free i) :
    Admits f j s ↔ Admits (θ ∘ f) j s := by
  refine ⟨admissible_lift θ f j,?_⟩
  intro found
  obtain ⟨t,sub,small⟩ := minimal_inside (θ ∘ f) j free s away found
  obtain ⟨A,move,ns⟩ := small.2.1
  have seen : Detected (θ ∘ f) j free A := ⟨move.1,.inr ⟨t,small,move⟩⟩
  obtain ⟨U,c,nz,scale,hit⟩ := descended_transport θ f j free hj units lines words
    (admissible_dimension (θ ∘ f) j found) small seen
  obtain ⟨live,B,off,eq⟩ := hit
  exact ⟨U,⟨live,B,fun i hi => off i (fun h => hi (sub h)),eq⟩,nonscalar_down θ nz scale ns⟩

theorem minimal_iff (s : Finset I) :
    Minimal f j free s ↔ Minimal (θ ∘ f) j free s := by
  have test := admissible_iff θ f j free hj units lines words
  constructor
  · rintro ⟨away,adm,least⟩
    exact ⟨away,(test s away).mp adm,fun t proper h => least t proper
      ((test t (fun i hi => away i (proper.1 hi))).mpr h)⟩
  · rintro ⟨away,adm,least⟩
    exact ⟨away,(test s away).mpr adm,fun t proper h => least t proper
      ((test t (fun i hi => away i (proper.1 hi))).mp h)⟩

theorem detected_lift {A : Matrix (D j) (D j) J} (h : Detected f j free A) :
    Detected (θ ∘ f) j free (A.map θ) := by
  refine ⟨matrix_map_ne θ h.1,?_⟩
  rcases h.2 with one|⟨s,small,moved⟩
  · exact .inl one
  · exact .inr ⟨s,(minimal_iff θ f j free hj units lines words s).mp small,
      transported_lift θ f j moved⟩

theorem detected_down {A : Matrix (D j) (D j) Ω} (h : Detected (θ ∘ f) j free A) :
    ∃ (U : Matrix (D j) (D j) J) (c : Ω),c ≠ 0 ∧ U.map θ = c • A ∧ Detected f j free U := by
  rcases h.2 with one|⟨s,small,_⟩
  · obtain ⟨U,c,nz,scale⟩ := letter_scale θ f j free units lines hj h
    refine ⟨U,c,nz,scale,?_,.inl one⟩
    intro zero
    apply smul_ne_zero nz h.1
    rw [← scale,zero]
    ext
    simp
  · obtain ⟨U,c,nz,scale,hit⟩ := descended_transport θ f j free hj units lines words
      (admissible_dimension (θ ∘ f) j small.2.1) small h
    exact ⟨U,c,nz,scale,hit.1,.inr
      ⟨s,(minimal_iff θ f j free hj units lines words s).mpr small,hit⟩⟩

end Holant.Oracle.Chart.Seed
