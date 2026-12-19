import Holant.MachineLoops
import Holant.MachineTables

/-!
# Least propagation by bounded reachability

Each synchronous round can increase the active vertex count only
until every vertex is active. The bound uses the actual number of
potential labels, independent of the number of their histories.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Propagation
open scoped Classical
variable {V : Type} (seed : V → Prop) (step : V → V → Prop)

def reached : ℕ → V → Prop
  | 0 => seed
  | k+1 => fun i => reached k i ∨ ∃ j, reached k j ∧ step j i

def Closed (s : V → Prop) : Prop := (∀ i, seed i → s i) ∧ (∀ i j, s i → step i j → s j)

theorem least {s : V → Prop} (hs : Closed seed step s) (n : ℕ) :
    ∀ i, reached seed step n i → s i := by
  induction n with
  | zero => exact hs.1
  | succ n ih =>
    intro i h
    rw [reached] at h
    exact h.elim (ih i) (fun ⟨j,hj,e⟩ => hs.2 j i (ih j hj) e)

theorem grows (n : ℕ) (i : V) (h : reached seed step n i) : reached seed step (n+1) i := by
  rw [reached]
  exact .inl h

theorem includes (n : ℕ) (i : V) (hi : seed i) : reached seed step n i := by
  induction n with
  | zero => exact hi
  | succ n ih => exact grows seed step n i ih

theorem stable {n : ℕ} (h : Closed seed step (reached seed step n)) :
    Closed seed step (reached seed step (n+1)) :=
  ⟨includes seed step _,fun i j hi e => grows seed step _ _ (h.2 _ j (least seed step h _ i hi) e)⟩

variable [Fintype V]
def active (n : ℕ) := Finset.univ.filter (reached seed step n)

theorem growth (n : ℕ) (h : ¬Closed seed step (reached seed step n)) :
    n < (active seed step n).card := by
  induction n with
  | zero =>
    by_contra! hz
    have he : active seed step 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    apply h
    refine ⟨includes seed step _,?_⟩
    intro i j hi
    exact (Finset.notMem_empty i (he ▸ (show i ∈ active seed step 0 from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))).elim
  | succ n ih =>
    have old : ¬Closed seed step (reached seed step n) := fun z => h (stable seed step z)
    have inc : active seed step n ⊂ active seed step (n+1) := by
      constructor
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,grows seed step n i (Finset.mem_filter.mp hi).2⟩
      intro eq
      refine old ⟨includes seed step n,?_⟩
      intro i j hi e
      have hnew : reached seed step (n+1) j := by
        rw [reached]
        exact .inr ⟨i,hi,e⟩
      exact (Finset.mem_filter.mp (eq (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnew⟩))).2
    exact (Nat.succ_le_of_lt (ih old)).trans_lt (Finset.card_lt_card inc)

def closure := reached seed step (Fintype.card V)

theorem closed : Closed seed step (closure seed step) := by
  by_contra h
  exact (growth seed step _ h).not_ge (Finset.card_le_univ _)

theorem universal (i : V) :
    closure seed step i ↔ ∀ s, Closed seed step s → s i :=
  ⟨fun e _ h => least seed step h _ i e,fun h => h _ (closed seed step)⟩

end Holant.Oracle.Propagation
