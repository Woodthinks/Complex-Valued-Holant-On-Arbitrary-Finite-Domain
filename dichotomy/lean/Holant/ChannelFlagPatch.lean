import Holant.ChannelFlagMoment

/-!
# One local LP distribution

An occurrence is one block at one incidence. Distinct incidences may name
the same global block. A table selects one occurrence per position. Its
entries are given in the specified reference frames. No compatibility of
the other choices of blocks is assumed in forming these tests.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset
open scoped Classical

variable {K E W : Type} [Field K] {V : E → Type}
  [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)]

structure Patch (K : Type) [Field K] {E : Type} (V : E → Type)
    [∀ e, AddCommGroup (V e)] [∀ e, Module K (V e)] where
  Occ : Type
  [occFin : Fintype Occ]
  [occDec : DecidableEq Occ]
  Pos : Type
  [posFin : Fintype Pos]
  [posDec : DecidableEq Pos]
  Label : Type
  [labelFin : Fintype Label]
  edge : Occ → E
  pick : Label → Pos → Occ
  dual : Pos → Bool
  basis : Frames K (fun j => V (edge j))
  entry : ∀ t, Coords K (fun j => V (edge j)) (pick t) → K

attribute [instance] Patch.occFin Patch.occDec Patch.posFin Patch.posDec Patch.labelFin

instance axisFin {B : Type} [AddCommGroup B] [Module K B] [Finite B] :
    Fintype (Basis (Index K B) K B) := by
  let _ := Fintype.ofFinite B
  exact Fintype.ofInjective (fun b : Basis (Index K B) K B => (⇑b))
    (fun _ _ h => DFunLike.ext _ _ (congrFun h))

namespace Patch
variable (P : Patch K V)

abbrev Chart := Frames K (fun j => V (P.edge j))
abbrev Idx (j : P.Occ) := Index K (V (P.edge j))
abbrev Cell (t : P.Label) := Coords K (fun j => V (P.edge j)) (P.pick t)
abbrev Vector := ∀ j : P.Occ, P.Idx j → ℝ
abbrev Local := Tuple K (fun j => V (P.edge j))

def Enabled (b : P.Chart) (t : P.Label) (r : P.Cell t) : Prop :=
  Table.transform (P.pick t) P.dual P.basis b (P.entry t) r ≠ 0

def score (w : P.Vector) (t : P.Label) (r : P.Cell t) : ℝ :=
  ∑ i, signed (P.dual i) (w (P.pick t i) (r i))

def admissible (x : Tuple K V) : Prop :=
  ∀ t, (fun j => x (P.edge j)) ∈ Table.feasible (P.pick t) P.dual P.basis (P.entry t)

structure Sample (b : P.Chart) (m : ℝ) (w : P.Vector) : Prop where
  pos : 0 ≤ m
  bound : ∀ j i, -m ≤ w j i ∧ w j i ≤ m
  ordered : ∀ j, Monotone (w j)
  safe : ∀ t r, P.Enabled b t r → P.score w t r ≤ 0

variable {P} {b : P.Chart} {m : ℝ} {w : P.Vector}

theorem Sample.box (h : P.Sample b m w) (j : P.Occ) : Box (fun i => w j i / m) := by
  intro i
  rcases h.pos.eq_or_lt with e|e
  · simp [← e]
  · rw [le_div_iff₀ e,div_le_iff₀ e,neg_one_mul,one_mul]
    exact h.bound j i

def Sample.flag (h : P.Sample b m w) : P.Local :=
  fun j => frame (b j) _ (h.box j)

theorem Sample.sorted (h : P.Sample b m w) (j : P.Occ) : Sorted (h.flag j) (b j) :=
  sorted_frame _ _ (fun _ _ e => div_le_div_of_nonneg_right (h.ordered j e) h.pos)

theorem Sample.value (h : P.Sample b m w) (j : P.Occ) (i : P.Idx j) :
    (h.flag j).ht (b j i) = w j i / m := frame_at _ _ _ _

theorem Sample.mass_value (h : P.Sample b m w) (j : P.Occ) (i : P.Idx j) :
    m * (h.flag j).ht (b j i) = w j i := by
  rw [h.value]
  rcases h.pos.eq_or_lt with e|e
  · obtain ⟨a,d⟩ := h.bound j i
    rw [← e,zero_mul]
    linarith
  · exact mul_div_cancel₀ _ e.ne'

theorem Sample.feasible (h : P.Sample b m w) (t : P.Label) :
    h.flag ∈ Table.feasible (P.pick t) P.dual P.basis (P.entry t) := by
  refine (Table.feasible_iff (c := b) (fun j => (h.sorted j).1)).mpr fun r hr => ?_
  have he : Table.weight (P.pick t) P.dual h.flag b r = P.score w t r / m := by
    rw [Table.weight,score,div_eq_mul_inv,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [h.value]
    cases P.dual i <;> simp [signed,div_eq_mul_inv]
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (h.safe _ _ hr) h.pos

theorem admissible_iff (x : Tuple K V) (b : P.Chart) (hx : ∀ j, Sorted (x (P.edge j)) (b j)) :
    P.admissible x ↔ P.Sample b 1 (fun j i => (x (P.edge j)).ht (b j i)) := by
  have hc : Fits (fun j => x (P.edge j)) b := fun j => (hx j).1
  constructor
  · exact fun h => ⟨zero_le_one,fun j => coordinate_box _ _,fun j => (hx j).2,
      fun t => (Table.feasible_iff hc).mp (h t)⟩
  · exact fun h t => (Table.feasible_iff hc).mpr (h.safe t)

end Patch

end Holant.Channel.Filtration
