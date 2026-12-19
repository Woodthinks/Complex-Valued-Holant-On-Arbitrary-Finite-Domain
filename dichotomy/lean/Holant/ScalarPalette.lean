import Holant.ScalarUnits
import Mathlib.Algebra.Polynomial.Roots

/-! A size-uniform finite set for products, quotients and roots.
No choice of logarithm or algebraicity of the menu is required. -/
set_option autoImplicit false
noncomputable section
namespace Holant.PhaseFlow.Palette
open Finset
open scoped Classical
variable {X : Type} [Fintype X] {n : ℕ} {M N : Set ℂ}

def products (M : Set ℂ) (n : ℕ) : Set ℂ :=
  ⋃ k ∈ Set.Iic n, Set.range fun f : Fin k → M => ∏ j, (f j).val

theorem finite_products (h : M.Finite) (n : ℕ) : (products M n).Finite := by
  let _ := h.fintype
  exact (Set.finite_Iic n).biUnion fun k _ => Set.finite_range _

theorem prod (h : Fintype.card X ≤ n) {f : X → ℂ}
    (hf : ∀ i, f i ∈ M) : ∏ i, f i ∈ products M n := by
  let e := (Fintype.equivFin X).symm
  exact Set.mem_iUnion.mpr ⟨_,Set.mem_iUnion.mpr
    ⟨h,⟨fun i => ⟨f (e i),hf _⟩,e.prod_comp f⟩⟩⟩

def roots (M : Set ℂ) (n : ℕ) : Set ℂ :=
  ⋃ k ∈ Set.Icc 1 n, ⋃ x ∈ M, (Polynomial.nthRootsFinset k x : Set ℂ)

theorem finite_roots (h : M.Finite) (n : ℕ) : (roots M n).Finite :=
  (Set.finite_Icc 1 n).biUnion fun _ _ => h.biUnion fun _ _ => Finset.finite_toSet _

theorem root {x : ℂ} {k : ℕ} (hk : 0 < k) (hb : k ≤ n) (h : x ^ k ∈ M) :
    x ∈ roots M n := by
  exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨⟨hk,hb⟩,Set.mem_iUnion.mpr
    ⟨_,Set.mem_iUnion.mpr ⟨h,(Polynomial.mem_nthRootsFinset hk (x^k)).mpr rfl⟩⟩⟩⟩

def residual (M : Set ℂ) (b n : ℕ) :=
  roots (Set.image2 (· / ·) (products M b) (products M b)) n

theorem finite_residual (h : M.Finite) (b n : ℕ) : (residual M b n).Finite :=
  finite_roots ((finite_products h b).image2 _ (finite_products h b)) n

end Holant.PhaseFlow.Palette
