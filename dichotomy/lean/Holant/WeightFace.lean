import Holant.WeightTilt
import Holant.WeightControl

/-!
# The zero face is determined by individual labels

If the conditional mean at one port preserves the other port spaces
under the tilts, no tuple can disappear while all its labels survive.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

open Filter Topology
variable [Fintype J] [Fintype D] {ℓ : J → X → D} {p s : X → ℝ}
  {U : J → Submodule ℝ (X → ℝ)}

def surviving (ℓ : X → D) (s : X → ℝ) (d : D) :=
  ∃ x, ℓ x = d ∧ s x = 0

omit [Fintype D] [Fintype J] in
theorem common_bound (hp : ∀ x, 0 < p x) (s : X → ℝ) (ℓ : J → X → D) (x : X)
    (h : ∀ j, surviving (ℓ j) s (ℓ j x)) :
    ∃ d, 0 < d ∧ ∀ n j, d ≤ marginal (ℓ j) (cool p s n) (ℓ j x) := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ p ⟨x,mem_univ _⟩
  refine ⟨p a,hp a,fun n j => ?_⟩
  obtain ⟨y,e,hy⟩ := h j
  have hn (z) : 0 ≤ cool p s n z := (tilt_pos hp _ _).le
  rw [← e]
  exact (ha y (mem_univ _)).trans
    ((kept p s n y hy).symm.le.trans (point_le (ℓ j) _ hn y))

theorem local_faces (hp : ∀ x, 0 < p x) (hs : ∀ x, 0 ≤ s x)
    (w : J → X → ℝ) (hw : ∀ j, w j ∈ U j) (eq : ∑ j, w j = s)
    (h : ∀ n, Invariant ℓ (cool p s n) U) (x : X) :
    s x = 0 ↔ ∀ j, surviving (ℓ j) s (ℓ j x) := by
  refine ⟨fun e _ => ⟨x,rfl,e⟩,fun g => ?_⟩
  obtain ⟨d,hd,hl⟩ := common_bound hp s ℓ x g
  have ht := (cool_size p hs).const_mul (rate (Fintype.card J))
  rw [mul_zero] at ht
  have e : d * |s x| ≤ 0 := by
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro n
    simpa only [eq,Finset.card_univ] using
      (h n).control x hd.le (hl n) univ w (fun j _ => hw j)
  exact (hs x).antisymm' (by
    rw [abs_of_nonneg (hs x)] at e
    exact nonpos_of_mul_nonpos_right e hd)

end Holant.Weight
