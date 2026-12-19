import Holant.ClassicalToralColumn
import Holant.EmpiricalRead
import Holant.EmpiricalDensity
import Holant.TorusStabilizer

/-!
# The conservation law on a nonzero physical block

For each active incidence the toral eigencoordinates on its whole label
split into a scalar and one centered coordinate on each position.
A stabilizing family therefore has constant sum along every supported
tuple of positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Local Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} (A : W.Diagonal r) {v : V} (a : W.LabelsAt v)

abbrev basisAt (x : W.Positions v) : Rot (W.Row v a x) :=
  (A ⟨v,x.1⟩).F (a x.1) x.2

abbrev directionAt (x : W.Positions v) :=
  Slot.Toral.axis ((A ⟨v,x.1⟩).label (a x.1)) x.2

variable [DecidableEq D] (w : Directions (r.localDirections v))

omit [DecidableEq D] in
theorem expand_columns :
    r.expanded w = kron (fun t : I v => N.rotated r.Q ⟨v,t⟩) *ᵥ
      Change.Torus.turn (System.localQ r.Q v) (r.output w) := by
  change kron (N.maps v) *ᵥ r.output w = kron (fun t =>
    N.maps v t * (System.localQ r.Q v t).val) *ᵥ _
  rw [← kron_mul, ← Matrix.mulVec_mulVec, Change.Torus.back]

omit [DecidableEq D] in
theorem source_sum (c : ℂ) (y : ∀ j : I v, N.Kept ⟨v,j⟩ → ℝ)
    (hy : ∀ j, y j ∈ toral (N.returnSet ⟨v,j⟩) (r.Q ⟨v,j⟩))
    (hs : ∀ x, Change.Torus.turn (System.localQ r.Q v) (N.rescaled r.c v) x ≠ 0 →
      (∑ j, y j (x j)) = 0)
    (x : Config (W.Row v a))
    (hx : Change.Torus.turn (basisAt A a)
      (c • Slot.Array.localKet (W.grids v) (r.expanded w) a) x ≠ 0) :
    (∑ j, y j ((A ⟨v,j⟩).label (a j) (fun i => x ⟨j,i⟩))) = 0 := by
  rw [expand_columns w] at hx
  obtain ⟨u,hu,ht⟩ := Slot.Array.has_source (W.grids v) a
    (fun t => (A ⟨v,t⟩).F (a t)) (fun t => N.rotated r.Q ⟨v,t⟩)
    (Change.Torus.turn (System.localQ r.Q v) (r.output w)) c x hx
  exact (Finset.sum_congr rfl fun j _ =>
    (((A ⟨v,j⟩).fit (a j)).reads (u j) _ (ht j) _ (hy j)).symm).trans
      (hs u ((r.output_support w u).mp hu))

theorem constant_sum (H : Physical S) (c : ℂ) (j : I v) (hj : ∃ k, k ≠ j)
    (z : N.Kept ⟨v,j⟩ → ℝ) (hz : z ∈ toral (N.returnSet ⟨v,j⟩) (r.Q ⟨v,j⟩)) :
    ∃ (y : ∀ t : I v, N.Kept ⟨v,t⟩ → ℝ) (b : ℝ),
      (∀ t, y t ∈ toral (N.returnSet ⟨v,t⟩) (r.Q ⟨v,t⟩)) ∧ y j = z ∧
      ∀ x, Change.Torus.turn (basisAt A a)
        (c • Slot.Array.localKet (W.grids v) (r.expanded w) a) x ≠ 0 →
        (∑ i : W.Positions v, directionAt A a i (y i.1) (x i)) = b := by
  obtain ⟨y,hy,hj',hs⟩ := (r.frames.1 v).stabilizes j hj z hz
  choose b hb using fun t => (A ⟨v,t⟩).decompose (a t) H (hy t)
  refine ⟨y, - ∑ t, b t, hy, hj', fun x hx => ?_⟩
  have he := source_sum A a w c y hy hs x hx
  simp only [hb, Finset.sum_add_distrib] at he
  rw [Fintype.sum_sigma]
  exact eq_neg_of_add_eq_zero_right he

end Sites.Selection

end Holant.Pauli

