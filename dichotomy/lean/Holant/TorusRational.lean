import Holant.WeightPrice
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Recovery of a real subspace from its rational points. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset Module
open scoped Classical
variable {X : Type}

def rational (V : Submodule ℝ (X → ℝ)) : Submodule ℚ (X → ℚ) where
  carrier := {a | lift a ∈ V}
  zero_mem' := by
    change lift (0 : X → ℚ) ∈ V
    rw [show lift (0 : X → ℚ) = 0 by ext; simp [lift]]
    exact V.zero_mem
  add_mem' := by
    intro a b ha hb
    change lift (a+b) ∈ V
    have he : lift (a+b) = lift a + lift b := by ext; simp [lift]
    rw [he]
    exact V.add_mem ha hb
  smul_mem' := by
    intro r a ha
    change lift (r • a) ∈ V
    have he : lift (r • a) = (r : ℝ) • lift a := by ext; simp [lift]
    rw [he]
    exact V.smul_mem _ ha

theorem rational_le (V : Submodule ℝ (X → ℝ)) : extend (rational V) ≤ V := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  exact ha

theorem rational_span [Fintype X] (V : Submodule ℝ (X → ℝ))
    (hf : ∀ a ∈ V, ∀ φ : ℝ →ₗ[ℚ] ℝ, (φ ∘ a) ∈ V) : extend (rational V) = V := by
  apply le_antisymm (rational_le V)
  intro p hp
  let b := Free.chooseBasis ℚ ℝ
  let A := univ.biUnion fun x => (b.repr (p x)).support
  let f i x := b.repr (p x) i
  have h (i) : f i ∈ rational V := by
    let φ := (Algebra.linearMap ℚ ℝ).comp (b.coord i)
    have he : lift (f i) = φ ∘ p := by
      ext x
      simp [f,φ,lift,Basis.coord_apply]
    change lift (f i) ∈ V
    rw [he]
    exact hf _ hp _
  have e : (∑ i ∈ A, b i • lift (f i)) = p := by
    ext x
    rw [Finset.sum_apply]
    calc
      _ = ∑ i ∈ (b.repr (p x)).support, (b.repr (p x)) i • b i := by
        rw [sum_subset (s₁ := (b.repr (p x)).support) (s₂ := A)
          (fun i hi => mem_biUnion.mpr ⟨x,mem_univ _,hi⟩)
          (f := fun i => (b.repr (p x)) i • b i)
          (fun i _ hn => by simp [Finsupp.notMem_support_iff.mp hn])]
        apply sum_congr rfl
        intro i _
        simp [lift,f,Rat.smul_def,mul_comm]
      _ = p x := b.linearCombination_repr _
  exact e ▸ (extend (rational V)).sum_mem (t := A)
    (fun i _ => (extend (rational V)).smul_mem (b i) (lift_mem (h i)))

end Holant.Weight
