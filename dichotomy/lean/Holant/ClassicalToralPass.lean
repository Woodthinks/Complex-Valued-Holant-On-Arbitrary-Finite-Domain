import Holant.ClassicalToralTrace

/-!
# Toral passage between the two ends of a pure pair

The centered toral spaces are identified by the rotated matrix. This
is a statement about the entire support of the matrix, so it also
holds after nonzero diagonal rescalings.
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

abbrev imageAt (i : W.Positions v) :=
  Slot.Toral.image ((A ⟨v,i.1⟩).label (a i.1)) i.2
    (toral (N.returnSet ⟨v,i.1⟩) (r.Q ⟨v,i.1⟩))

theorem small_axis (i : W.Positions v) (h : ¬ ∃ j, j ≠ i.1)
    {p : W.Row v a i → ℝ} (hp : p ∈ imageAt A a i) : p = 0 := by
  have hj : ({i.1} : Finset (I v))ᶜ = ∅ := by
    ext j
    simp [show j = i.1 from Classical.byContradiction fun e => h ⟨j,e⟩]
  let K := Local I N.Kept v
  have hu := (r.L.spot v).full i.1
  have hb : Fintype.card (N.Kept ⟨v,i.1⟩) ≤ 1 := by
    rw [← Matrix.rank_of_isUnit _ hu.isUnit,
      Change.reduced_opposite _ _ (Change.Bundle.view K ∅) hj.symm]
    exact (Matrix.rank_le_card_width _).trans_eq (by simp [Change.Slice])
  have hg := Fintype.card_le_one_iff.mp hb
  obtain ⟨z,_,rfl⟩ := hp
  have g (x y : W.Row v a i) : directionAt A a i z x = directionAt A a i z y := by
    rw [← sub_eq_zero, directionAt, Slot.Toral.axis_diff]
    exact sub_eq_zero.mpr (congrArg z (hg _ _))
  funext x
  have e := Slot.Toral.axis_sum ((A ⟨v,i.1⟩).label (a i.1)) i.2 z
  rw [Finset.sum_congr (s₂ := Finset.univ) rfl (fun y _ => g y x),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := W.Row v a i))

variable [DecidableEq D] (w : Directions (r.localDirections v)) (H : Physical S)
  (c : ℂ) (hf : c • Slot.Array.localKet (W.grids v) (r.expanded w) a ≠ 0)
  {i j : W.Positions v}
  (Q : Change.Paired (c • Slot.Array.localKet (W.grids v) (r.expanded w) a) i j)

include H hf in
theorem transmit (k : W.Positions v) (p : W.Row v a k → ℝ) (hp : p ∈ imageAt A a k) :
    ∃ u : ∀ t, W.Row v a t → ℝ, (∀ t, u t ∈ imageAt A a t) ∧ u k = p ∧
      ∀ x y, (Q.rotated (basisAt A a)).val x y ≠ 0 → u i x + u j y = 0 := by
  by_cases he : ∃ l, l ≠ k.1
  · obtain ⟨z,hz,rfl⟩ := hp
    obtain ⟨y,b,hy,hk,hs⟩ := constant_sum A a w H c k.1 he z hz
    exact ⟨fun t => directionAt A a t (y t.1), fun t => ⟨_,hy t.1,rfl⟩,
      congrArg (directionAt A a k) hk,
      Q.centered_on_pair (basisAt A a) (fun t => directionAt A a t (y t.1))
        (fun t => Slot.Toral.axis_sum ((A ⟨v,t.1⟩).label (a t.1)) t.2 (y t.1)) b hf hs⟩
  exact ⟨0, fun t => Submodule.zero_mem _, (small_axis A a k he hp).symm, by simp⟩

end Sites.Selection

end Holant.Pauli

