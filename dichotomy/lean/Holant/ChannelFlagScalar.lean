import Holant.ChannelFlagMarked

/-!
# Scalar inequalities at a fixed block decomposition

The scalar action gives one signed linear form per tuple of blocks.
The maximal support solution deletes simultaneously every tuple that
could be deleted by any such degeneration.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

namespace Program

open Poly Oracle

variable (G : W → Patch K V)


abbrev Label := Σ v : W, (G v).Label

def present (u : Label G) : Prop := ∃ r, (G u.1).entry u.2 r ≠ 0

def sumAt (w : E → ℝ) (u : Label G) : ℝ :=
  ∑ i, signed ((G u.1).dual i) (w ((G u.1).edge ((G u.1).pick u.2 i)))

def scalar : Label G → Row E := fun u =>
  if present G u then
    -∑ i, polar ((G u.1).dual i) (atom ((G u.1).edge ((G u.1).pick u.2 i)))
  else 0

variable [Fintype E] {G} {y : Tuple K V} {w : E → ℝ} {u : Label G}

theorem eval_scalar (w : E → ℝ) (u : Label G) :
    eval (scalar G u) w = if present G u then -sumAt G w u else 0 := by
  by_cases h : present G u <;> simp [scalar,h,sumAt]

theorem scalar_iff : Feasible (scalar G) w ↔ ∀ u, present G u → sumAt G w u ≤ 0 := by
  constructor
  · intro h u hu
    simpa [eval_scalar,hu] using h u
  · intro h u
    by_cases hu : present G u
    · simpa [eval_scalar,hu] using h u hu
    · simp [eval_scalar,hu]

theorem remove_iff (h : Maximal (scalar G) w) :
    present G u ∧ sumAt G w u < 0 ↔
      present G u ∧ ∃ z, Feasible (scalar G) z ∧ sumAt G z u < 0 := by
  constructor
  · exact fun ht => ⟨ht.1,w,h.1,ht.2⟩
  · rintro ⟨hu,z,hz,hs⟩
    refine ⟨hu,?_⟩
    have m := h.2 z hz u
    simp only [eval_scalar,ite_eq_left hu,neg_pos] at m
    exact m hs

omit [Fintype E] in
theorem scalar_heights (h : ¬ Split G y) :
    ∃ w : E → ℝ, ∀ v j (u : V ((G v).edge j)), u ≠ 0 →
      (y ((G v).edge j)).ht u = w ((G v).edge j) := by
  refine ⟨fun e => if ht : ∃ u : V e, u ≠ 0 then (y e).ht ht.choose else 0,?_⟩
  intro v j u hu
  have ht : ∃ t : V ((G v).edge j), t ≠ 0 := ⟨u,hu⟩
  simp only [dite_true,ht]
  exact le_antisymm (le_of_not_gt fun h' => h ⟨v,j,_,_,ht.choose_spec,hu,h'⟩)
    (le_of_not_gt fun h' => h ⟨v,j,_,_,hu,ht.choose_spec,h'⟩)

omit [Fintype E] in
theorem scalar_fits (h : ∀ v j (u : V ((G v).edge j)), u ≠ 0 →
    (y ((G v).edge j)).ht u = w ((G v).edge j)) (v : W) (b : (G v).Chart) :
    Fits (fun j => y ((G v).edge j)) b := by
  intro j u i hi
  have hu : u ≠ 0 := by rintro rfl; simp at hi
  exact le_of_eq ((h v j _ ((b j).ne_zero i)).trans (h v j _ hu).symm)

omit [Fintype E] in
theorem scalar_weight (h : ∀ v j (u : V ((G v).edge j)), u ≠ 0 →
    (y ((G v).edge j)).ht u = w ((G v).edge j)) (v : W) (t : (G v).Label)
    (b : (G v).Chart) (r : (G v).Cell t) :
    Table.weight ((G v).pick t) (G v).dual (fun j => y ((G v).edge j)) b r =
      sumAt G w ⟨v,t⟩ := by
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (signed _) (h v _ _ ((b _).ne_zero _))

theorem scalar_feasible (hy : admissible G y)
    (h : ∀ v j (u : V ((G v).edge j)), u ≠ 0 →
      (y ((G v).edge j)).ht u = w ((G v).edge j)) : Feasible (scalar G) w := by
  apply scalar_iff.mpr
  rintro ⟨v,t⟩ ⟨r,hr⟩
  rw [← scalar_weight h v t (G v).basis r]
  exact (Table.feasible_iff (scalar_fits h v (G v).basis)).mp (hy v t) r (by rw [Table.id]; exact hr)


end Program

end Holant.Channel.Filtration