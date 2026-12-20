import Holant.MachineRelayPad

/-! Support on a fixed-width carrier descends along the same injective
field embedding used to compare the numerical and physical packets. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Propagation
open Matrix
open scoped Classical

variable {D K L : Type} [Fintype D] [Field K] [Field L] {w : ℕ}
  (width : Fintype.card D ≤ w)

def unpack (M : Matrix (Fin w × Fin w) (Fin w × Fin w) K) :
    Matrix (D × D) (D × D) K := M.submatrix (pairPos width) (pairPos width)

theorem unpack_pack (M : Matrix (D × D) (D × D) K) :
    unpack width (pack width M) = M := by
  ext i j
  exact embed_cell width M i j

theorem pack_map (φ : K →+* L) (M : Matrix (D × D) (D × D) K) :
    (pack width M).map φ = pack width (M.map φ) := by
  ext i j
  simp only [pack_apply,embed,Matrix.map_apply,Matrix.of_apply]
  split <;> simp

theorem unpack_map (φ : K →+* L) (M : Matrix (Fin w × Fin w) (Fin w × Fin w) K) :
    (unpack width M).map φ = unpack width (M.map φ) := rfl

theorem pack_of_map_pack (φ : K →+* L)
    (M : Matrix (Fin w × Fin w) (Fin w × Fin w) K)
    (N : Matrix (D × D) (D × D) L) (matched : M.map φ = pack width N) :
    ∃ Q : Matrix (D × D) (D × D) K,pack width Q = M := by
  refine ⟨unpack width M,?_⟩
  ext i j
  apply φ.injective
  have h : (pack width (unpack width M)).map φ = M.map φ := by
    rw [pack_map,unpack_map,matched,unpack_pack]
  exact congrFun (congrFun h i) j

end Holant.Oracle.Propagation
