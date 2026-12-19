import Holant.ClassicalToralPass
import Holant.ClassicalToralWire

/-!
# All physical passages preserve the traceless weight spaces

The same coordinates work for every tuple and every choice of the
factorization of a paired ket.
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

abbrev weightSpace (x : W.Point) := (A x.1).space x.2
abbrev coordinates (x : W.Point) := (A x.1).columns x.2
abbrev tag (x : W.Point) := (A x.1).mark x.2.1 x.2.2

theorem tag_iff (x : W.Point) (u v : SpaceAt x) :
    tag A x u = tag A x v ↔ ∀ z ∈ weightSpace A x, z u = z v := by
  rw [tag, (A x.1).mark_iff]
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    exact h z hz
  exact fun h z hz => h _ ⟨z,hz,rfl⟩

variable [DecidableEq D] (w : ∀ v, Directions (r.localDirections v))

abbrev filteredAt (r : N.Toral) (w : ∀ v, Directions (r.localDirections v)) :=
  fun v => r.expanded (w v)

theorem pair_weight (H : Physical S) {c : ℂ}
    (h : Change.Ready (c • W.ketAt (filteredAt r w) v a))
    {i j : W.Positions v}
    (Q : Change.Paired (c • W.ketAt (filteredAt r w) v a) i j) :
    Slot.Toral.Preserves (imageAt A a i) (imageAt A a j)
      (Q.rotated (basisAt A a)).val := by
  have hf : c • W.ketAt (filteredAt r w) v a ≠ 0 := by
    intro hh
    have g := h.normalized
    rw [hh] at g
    simp [Change.NormOne] at g
  constructor
  · intro p hp
    obtain ⟨u,hu,hi,hm⟩ := transmit A a (w v) H c hf Q i p hp
    refine ⟨-u j, Submodule.neg_mem _ (hu j), fun x y hxy => ?_⟩
    rw [← hi]
    exact eq_neg_of_add_eq_zero_left (hm x y hxy)
  intro p hp
  obtain ⟨u,hu,hj,hm⟩ := transmit A a (w v) H c hf Q j p hp
  refine ⟨-u i, Submodule.neg_mem _ (hu i), fun y x hxy => ?_⟩
  rw [← hj]
  exact eq_neg_of_add_eq_zero_right (hm x y hxy)

variable {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

abbrev inFrame (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) :=
  (coordinates A x).valᴴ * M * (coordinates A y).valᴴᵀ

theorem Passage.weights (H : Physical S) (ha : W.Dual r A)
    (h : W.Passage (filteredAt r w) x y M) :
    Slot.Toral.Preserves (weightSpace A x) (weightSpace A y) (inFrame A (x := x) (y := y) M) := by
  cases h with
  | forward t z => exact Profile.diagonal_wire _ z (W.dual t) (ha t)
  | backward t z =>
    have h := (Profile.diagonal_wire (A t.val) z (W.dual t) (ha t)).transpose
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at h
    exact h
  | pair v a c h i j b Q => exact pair_weight A a w H h Q

end Sites.Selection

end Holant.Pauli

