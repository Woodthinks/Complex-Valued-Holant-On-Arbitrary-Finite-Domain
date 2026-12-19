import Holant.ScalarPalette
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Determinant-one normalization of a bounded matrix uses only a
bounded root of the inverse determinant. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.PhaseFlow.Palette
open Matrix
open scoped Classical

def determinants (L : Set ℂ) (d : ℕ) : Set ℂ :=
  ⋃ n ∈ Set.Iic d, Set.range fun a : Fin n → Fin n → L =>
    (Matrix.of (fun i j => (a i j).val)).det

theorem finite_determinants {L : Set ℂ} (h : L.Finite) (d : ℕ) : (determinants L d).Finite := by
  let _ := h.fintype
  exact (Set.finite_Iic d).biUnion fun _ _ => Set.finite_range _

def detScalars (L : Set ℂ) (d : ℕ) : Set ℂ :=
  roots ((fun a : ℂ => a⁻¹) '' determinants L d) d

def detNormalized (L : Set ℂ) (d : ℕ) : Set ℂ :=
  Set.image2 (· * ·) (detScalars L d) L

theorem finite_detNormalized {L : Set ℂ} (h : L.Finite) (d : ℕ) :
    (detNormalized L d).Finite :=
  (finite_roots ((finite_determinants h d).image _) _).image2 _ h

theorem determinant_mem {n d : ℕ} {L : Set ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hn : n ≤ d) (hA : ∀ i j, A i j ∈ L) : A.det ∈ determinants L d :=
  Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨hn,⟨fun i j => ⟨A i j,hA i j⟩,rfl⟩⟩⟩

theorem normalize_matrix {n d : ℕ} {L : Set ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) (hd : n ≤ d) (hA : ∀ i j, A i j ∈ L) (hdet : A.det ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (c • A).det = 1 ∧ ∀ i j, (c • A) i j ∈ detNormalized L d := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq A.det⁻¹ hn
  have hc₀ : c ≠ 0 := fun h => inv_ne_zero hdet (by rw [← hc,h,zero_pow hn.ne'])
  have hm : c ∈ detScalars L d :=
    root hn hd (by rw [hc]; exact ⟨_,determinant_mem hd hA,rfl⟩)
  refine ⟨c,hc₀,?_,fun i j => ⟨c,hm,A i j,hA i j,rfl⟩⟩
  rw [Matrix.det_smul,Fintype.card_fin,hc,inv_mul_cancel₀ hdet]

end Holant.PhaseFlow.Palette
