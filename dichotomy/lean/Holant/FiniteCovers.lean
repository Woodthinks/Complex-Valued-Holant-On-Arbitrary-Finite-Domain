import Holant.CoverSeparation
import Holant.Noetherian

/-! Uniform finite separation by values on actual two-permutation covers.
The subset is fixed by the state set alone. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open Gauge _root_.Holant.Directed MvPolynomial

variable {D : Type} [Fintype D]

def valueDifference (D : Type) [Fintype D] (c : Cover) : Equations D :=
  c.value (fun x => X (false,x)) - c.value (fun x => X (true,x))

def pairPoint (T U : Four D) (b : Variables D) := if b.1 then U b.2 else T b.2

theorem eval_valueDifference (T U : Four D) (c : Cover) :
    eval (pairPoint T U) (valueDifference D c) = c.value T - c.value U := by
  simp [valueDifference,Cover.value,map_sum,map_prod,pairPoint]

theorem finite_covers (D : Type) [Fintype D] :
    ∃ s : Finset Cover, ∀ T U : Four D,
      (∀ c : Cover, c.value T = c.value U) ↔ ∀ c ∈ s, c.value T = c.value U := by
  obtain ⟨s,h⟩ := finite_zero_subfamily (valueDifference D)
  exact ⟨s,fun T U => by simpa only [eval_valueDifference,sub_eq_zero] using h (eval (pairPoint T U))⟩

theorem finite_orbit_test (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset Cover, ∀ T U : Four D,
      (∃ g, rotate g (minimizer T) = minimizer U) ↔ ∀ c ∈ s, c.value T = c.value U := by
  obtain ⟨s,h⟩ := finite_covers D
  exact ⟨s,fun T U => (covers_iff_minimizers T U).symm.trans (h T U)⟩

theorem finite_pass_test (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset Cover, ∀ T U : Four D, (∀ c ∈ s, c.value T = c.value U) →
      (PassesBase T ↔ PassesBase U) := by
  obtain ⟨s,h⟩ := finite_covers D
  exact ⟨s,fun T U he => passes_of_values ((h T U).mpr he)⟩

theorem finite_null_test (D : Type) [Fintype D] [DecidableEq D] :
    ∃ s : Finset Cover, ∀ T : Four D,
      0 ∈ closure (orbit T) ↔ ∀ c ∈ s, c.value T = 0 := by
  classical
  obtain ⟨s,h⟩ := finite_covers D
  refine ⟨s.filter (fun c => 0 < c.n),fun T => ?_⟩
  rw [← vanishing_iff]
  constructor
  · exact fun hv c hc => hv c (Finset.mem_filter.mp hc).2
  intro he
  have hv : ∀ c : Cover, c.value T = c.value (0 : Four D) := by
    apply (h T _).mpr
    intro c hc
    by_cases hn : c.n = 0
    · have : IsEmpty (Fin c.n) := Fin.isEmpty_iff.mpr hn
      simp [Cover.value]
    · rw [he c (Finset.mem_filter.mpr ⟨hc,Nat.pos_of_ne_zero hn⟩)]
      simp [Cover.value,hn]
  intro c hn
  rw [hv]
  simp [Cover.value,Nat.ne_of_gt hn]

end Holant.Invariant
