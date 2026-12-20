import Holant.ClassicalSectorTuple

/-! Independent spectator registers can be summed with normalized
constant weights. The selected coordinate keeps its original weight. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open scoped Classical

variable {K : Type} [Fintype K] [DecidableEq K]
  {L : K → Type} [∀ k,Fintype (L k)]
  {R : Type} [CommSemiring R]

theorem sum_independent_normalized (k : K) (part : ∀ j,L j → R)
    (normalized : ∀ j,j ≠ k → ∑ a,part j a = 1) :
    (∑ row : ∀ j,L j, ∏ j,part j (row j)) = ∑ a,part k a := by
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_single k
  · intro j _ ne
    exact normalized j ne
  · intro missing
    exact (missing (Finset.mem_univ k)).elim

variable {F : Type} [Field F]

def averageFactor (k : K) (weight : L k → F) (j : K) : L j → F :=
  if h : j = k then fun a => weight (h ▸ a)
  else fun _ => (Fintype.card (L j) : F)⁻¹

omit [Fintype K] in
theorem averageFactor_selected (k : K) (weight : L k → F) :
    averageFactor k weight k = weight := by
  simp [averageFactor]

omit [Fintype K] in
theorem averageFactor_spectator_sum (k j : K) (weight : L k → F)
    (different : j ≠ k) (unit : (Fintype.card (L j) : F) ≠ 0) :
    (∑ a,averageFactor k weight j a) = 1 := by
  simp [averageFactor,different,nsmul_eq_mul,unit]

def averageValue (k : K) (weight : L k → F) (row : ∀ j,L j) : F :=
  ∏ j,averageFactor k weight j (row j)

theorem sum_averageValue (k : K) (weight : L k → F)
    (unit : ∀ j,j ≠ k → (Fintype.card (L j) : F) ≠ 0) :
    (∑ row,averageValue k weight row) = ∑ a,weight a := by
  unfold averageValue
  rw [sum_independent_normalized k (averageFactor k weight)
    (fun j different => averageFactor_spectator_sum k j weight different (unit j different))]
  rw [averageFactor_selected]

theorem averageValue_ne_zero (k : K) (weight : L k → F) (row : ∀ j,L j)
    (unit : ∀ j,j ≠ k → (Fintype.card (L j) : F) ≠ 0) :
    averageValue k weight row ≠ 0 ↔ weight (row k) ≠ 0 := by
  simp only [averageValue,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies]
  constructor
  · intro live
    simpa [averageFactor_selected] using live k
  · intro live j
    by_cases same : j = k
    · subst j
      simpa [averageFactor_selected] using live
    · simp [averageFactor,same,unit j same]

omit [Fintype K] [DecidableEq K] in
theorem card_cast_ne_zero_of_lt {p : ℕ} [CharP F p] (j : K)
    (positive : 0 < Fintype.card (L j)) (bound : Fintype.card (L j) < p) :
    (Fintype.card (L j) : F) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff F p]
  exact fun divides => bound.not_ge (Nat.le_of_dvd positive divides)

end Holant.Pauli.Display.SectorTuple
