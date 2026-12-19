import Holant.ChannelFlagDistribution

/-!
# Point distributions of admissible flags

A global family of flags may be recorded by one ordered basis per
block. Putting unit mass on the induced chart at each vertex gives
a feasible point that retains every strict gap of every ordered basis.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

variable [∀ e, Finite (V e)] [∀ e, FiniteDimensional K (V e)]

namespace Patch


variable {P : Patch K V} (x : Tuple K V) (b : P.Chart)

def single (c : P.Chart) : ℝ := if c = b then 1 else 0

def weights (c : P.Chart) : P.Vector :=
  fun j i => if c = b then (x (P.edge j)).ht (b j i) else 0

theorem concentrated (hx : P.admissible x) (hb : ∀ j, Sorted (x (P.edge j)) (b j)) :
    P.Distribution 1 (record x) (single (P := P) b) (weights (P := P) x b) := by
  constructor
  · simp [single]
  · intro c
    by_cases he : c = b
    · subst c
      unfold weights single
      simpa only [ite_true] using (admissible_iff x b hb).mp hx
    · refine ⟨by simp [single,he],fun j i => by simp [single,weights,he],
        fun j i k _ => by simp [weights,he],?_⟩
      intro t r _
      have z (a : Bool) : signed a 0 = 0 := by cases a <;> simp [signed]
      simp [score,weights,he,z]
  · intro j r
    rw [sum_eq_single_of_mem b (mem_univ _)]
    · simp only [record,weights,ite_true,volume_pivots (hb j).1 (hb j).2]
    · intro c _ h
      simp [weights,h]


end Patch

end Holant.Channel.Filtration