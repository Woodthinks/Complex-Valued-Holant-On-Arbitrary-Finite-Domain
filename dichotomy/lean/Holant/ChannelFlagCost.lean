import Holant.ChannelFlag
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Intrinsic flag volume and pairing

A nonzero determinant term matches the two lists of coordinates. An
adapted basis has minimum total height. Equality forces the matching
to preserve every height, allowing several flags to use the same matching.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

variable {x y : Flag K V} [Fintype I] [Fintype J]

theorem matching_same (b c : Basis I K V) :
    ∃ e : Equiv.Perm I, ∀ i, b.repr (c i) (e i) ≠ 0 := by
  classical
  have h : (b.toMatrix c).det ≠ 0 := by
    have g := congrArg Matrix.det (b.toMatrix_mul_toMatrix_flip c)
    rw [Matrix.det_mul,Matrix.det_one] at g
    exact left_ne_zero_of_mul_eq_one g
  rw [Matrix.det_apply'] at h
  obtain ⟨e,_,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e,fun i hi => he ?_⟩
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) hi)

theorem matching (b : Basis I K V) (c : Basis J K V) :
    ∃ e : J ≃ I, ∀ j, b.repr (c j) (e j) ≠ 0 := by
  let d := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis c))
  obtain ⟨e,h⟩ := matching_same (b.reindex d) c
  refine ⟨e.trans d.symm,fun j => ?_⟩
  simp only [Basis.repr_reindex_apply] at h
  exact h j

variable {b : Basis I K V} {c : Basis J K V}

theorem Adapted.min (hb : Adapted x b) (c : Basis J K V) : cost x b ≤ cost x c := by
  obtain ⟨e,he⟩ := matching b c
  rw [cost,← e.sum_comp]
  exact Finset.sum_le_sum (fun j _ => hb _ _ (he j))

theorem Adapted.preserve (hb : Adapted x b) (hc : Adapted x c)
    {e : J ≃ I} (he : ∀ j, b.repr (c j) (e j) ≠ 0) (j : J) :
    x.ht (b (e j)) = x.ht (c j) := by
  have l (i : J) : x.ht (b (e i)) ≤ x.ht (c i) := hb _ _ (he i)
  apply (l j).eq_or_lt.resolve_right
  intro h
  have v := hc.min b
  rw [cost,cost,← e.sum_comp] at v
  exact v.not_gt (Finset.sum_lt_sum (fun i _ => l i) ⟨j,mem_univ _,h⟩)

variable [Finite V] [FiniteDimensional K V]

abbrev Index (K V : Type) [Field K] [AddCommGroup V] [Module K V] := Fin (finrank K V)

def common (x y : Flag K V) : Basis (Index K V) K V :=
  (simultaneous x y (Module.finBasis K V)).choose

theorem first_common (x y : Flag K V) : Adapted x (common x y) :=
  (simultaneous x y (Module.finBasis K V)).choose_spec.1

theorem second_common (x y : Flag K V) : Adapted y (common x y) :=
  (simultaneous x y (Module.finBasis K V)).choose_spec.2

def volume (x : Flag K V) := cost x (common x x)

theorem volume_le (x : Flag K V) (b : Basis I K V) : volume x ≤ cost x b :=
  (first_common x x).min b

theorem volume_eq (h : Adapted x b) : volume x = ∑ i, x.ht (b i) :=
  le_antisymm (volume_le x b) (h.min _)

def pairing (x y : Flag K V) := ∑ i, x.ht (common x y i) * y.ht (common x y i)

theorem pairing_eq (hx : Adapted x b) (hy : Adapted y b) :
    pairing x y = ∑ i, x.ht (b i) * y.ht (b i) := by
  obtain ⟨e,he⟩ := matching (common x y) b
  rw [pairing,← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) ((first_common _ _).preserve hx he i)
      ((second_common _ _).preserve hy he i)

theorem pairing_comm (x y : Flag K V) : pairing x y = pairing y x := by
  rw [pairing_eq (second_common x y) (first_common x y)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end Holant.Channel.Filtration
