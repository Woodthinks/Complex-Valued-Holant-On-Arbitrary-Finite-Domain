import Holant.ChannelFlagSmithDiagonal

/-!
# Diagonal factors of invertible matrices

Every invertible matrix is diagonal in two integral frames.
Both signs of the edge valuation use the same unit-valued diagonal.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]


def diagUnit (u : D → Kˣ) : (Matrix D D K)ˣ :=
  ⟨Matrix.diagonal (fun i => (u i : K)),
   Matrix.diagonal (fun i => (((u i)⁻¹ : Kˣ) : K)),
   by rw [diagonal_mul_diagonal]; simp,
   by rw [diagonal_mul_diagonal]; simp⟩

variable (A : ValuationSubring K)

def transport (φ : R →+* K) := Units.map (φ.mapMatrix (m := D)).toMonoidHom

theorem to_diag (M : (Matrix D D K)ˣ) (hm : Apart ∅ M.val) :
    ∃ u : D → Kˣ, M = diagUnit u := by
  have h (i : D) : M.val i i ≠ 0 := by
    intro he
    have e : (M.val * M.inv) i i = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro j _
      by_cases hj : i = j
      · subst j
        rw [he,zero_mul]
      · rw [hm i j hj (by simp),zero_mul]
    rw [M.val_inv,one_apply_eq] at e
    exact one_ne_zero e
  refine ⟨fun i => Units.mk0 (M.val i i) (h i),Units.ext ?_⟩
  ext i j
  by_cases hi : i = j
  · subst j
    simp [diagUnit]
  simp [diagUnit,hi,hm i j hi (by simp)]

theorem smith (M : (Matrix D D K)ˣ) :
    ∃ (U V : (Matrix D D A)ˣ) (u : D → Kˣ),
      transport A.subtype U * M = diagUnit u * transport A.subtype V := by
  obtain ⟨U,V,h⟩ := diagonalize A (s := univ) M.val (by simp [Apart])
  obtain ⟨u,he⟩ := to_diag (transport A.subtype U * M * transport A.subtype V) h
  exact ⟨U,V⁻¹,u,by rw [map_inv,← he,mul_inv_cancel_right]⟩


end Smith

end Holant.Channel.Filtration