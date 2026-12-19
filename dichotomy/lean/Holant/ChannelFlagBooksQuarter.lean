import Holant.ChannelFlagBooksSpin
import Holant.ScalarPalette

/-! Fourth roots and products of a bounded number of eigenvalues suffice to
measure the difference between the two choices of torus weights. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Toral
open PhaseFlow.Palette

theorem quarter_mem (Z : Set ℂ) (a : ℝ) :
    quarter Z a ∈ roots (insert 1 Z) 4 := by
  apply root (k := 4) (by decide) le_rfl
  rw [quarter]
  split
  next h =>
    have ht : (Real.exp (a/4) : ℂ) ^ 4 = (Real.exp a : ℂ) := by
      rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
      congr 2
      norm_num
      ring
    rw [ht]
    exact Or.inr h
  exact Or.inl (one_pow _)

theorem quarter_ne (Z : Set ℂ) (a : ℝ) : quarter Z a ≠ 0 := by
  unfold quarter
  split <;> simp

end Holant.Pauli.Sites.Toral

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)
variable {Z : Set ℂ} {n : ℕ} (w t z : ∀ v,Directions (r.localDirections v))
  (v : V) (a : W.LabelsAt v)
  (H : Holant.Pauli.Physical S)

namespace Plan.Viewed
variable {P : Plan pin A F} (B : P.Viewed)
open PhaseFlow.Palette

def quarterList (Z : Set ℂ) (n : ℕ) := products (roots (insert 1 Z) 4) n

theorem finite_quarters (hz : Z.Finite) (n : ℕ) : (quarterList Z n).Finite :=
  finite_products (finite_roots (hz.insert _) _) _

omit [DecidableEq D] in
theorem quarterFactor_mem (x : I v → D) (hc : Fintype.card (I v) ≤ n) :
    r.quarterFactor z Z v x ∈ quarterList Z n :=
  PhaseFlow.Palette.prod (f := fun i => Toral.quarter Z ((z v i).val (x i))) hc
    (fun _ => Toral.quarter_mem _ _)

omit [DecidableEq D] in
theorem quarterFactor_ne (x : I v → D) : r.quarterFactor z Z v x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => Toral.quarter_ne _ _

include B in
theorem row_multiple (h : Aligned N.sides pin)
    (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z)
    (hc : Fintype.card (I v) ≤ n) :
    ∃ q : Config (W.Row v a) → ℂ,
      (∀ x,q x ∈ quarterList Z n) ∧ (∀ x,q x ≠ 0) ∧
      ∀ x,ket F (r.updated w t) v a x =
        q x * ket F (r.updated (fun v => r.adjust (w v) (z v)) t) v a x := by
  let q := fun x => r.quarterFactor z Z v (kind pin (r.refined pin) v (B.word v a x))
  exact ⟨q,fun _ => quarterFactor_mem _ _ _ hc,fun _ => quarterFactor_ne _ _ _,
    B.ratio w t z v a h hz⟩

end Plan.Viewed
end Holant.Pauli.Sites.Selection
