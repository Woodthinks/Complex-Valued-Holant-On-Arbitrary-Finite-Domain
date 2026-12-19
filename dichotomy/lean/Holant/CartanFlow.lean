import Holant.CartanProduct

/-! Orthogonal partial isometries on the compact brackets of one site. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped Classical
variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
  {B : ∀ i, Brackets (A i)} {Q : ∀ i, Form (A i)}

structure Flow (B : ∀ i, Brackets (A i)) (Q : ∀ i, Form (A i)) where
  F : ∀ i j, A j →ₗ[ℝ] A i
  adj : ∀ i j x y, (Q i).inner (F i j x) y = (Q j).inner x (F j i y)
  cyclic : ∀ i x y z, (Q i).inner ((B i).op x y) z = (Q i).inner ((B i).op z x) y
  triple : ∀ i j x, F i j (F j i (F i j x)) = F i j x
  shared : ∀ i j x y, (B i).op (F i j x) (F i j y) =
    F i j ((B j).op (F j i (F i j y)) (F j i (F i j x)))
  separate : ∀ i j k, j ≠ k → ∀ x y, (B i).op (F i j x) (F i k y) = 0
  cover : ∀ i, (⨆ j, LinearMap.range (F i j)) = ⊤ ∨ ∀ x y, (B i).op x y = 0

namespace Flow
variable (R : Flow B Q)
theorem ideal (i j : I) (x : A j) (y : A i) : (B i).op (R.F i j x) y ∈ range (R.F i j) := by
  rcases R.cover i with h|h
  · have he : (⨆ k, range (R.F i k)) ≤
        (range (R.F i j)).comap ((B i).op (R.F i j x)) := by
      apply iSup_le
      rintro k _ ⟨z,rfl⟩
      rw [Submodule.mem_comap]
      by_cases e : j = k
      · subst k
        rw [R.shared]
        exact mem_range_self _ _
      rw [R.separate i j k e]
      exact Submodule.zero_mem _
    rw [h] at he
    exact he (show y ∈ ⊤ from trivial)
  rw [h]
  exact Submodule.zero_mem _

theorem erase (i j : I) {x : A i} (hx : x ∈ range (R.F i j)) (y : A i) :
    (Q i).inner x (R.F i j (R.F j i y)) = (Q i).inner x y := by
  obtain ⟨z,rfl⟩ := hx
  rw [R.adj,R.triple,R.adj]

theorem remove (i j : I) (x : A j) (y : A i) :
    (B i).op (R.F i j x) (R.F i j (R.F j i y)) = (B i).op (R.F i j x) y := by
  apply Form.ext (Q i)
  intro z
  rw [R.cyclic,R.cyclic i _ y]
  apply R.erase
  rw [(B i).skew]
  exact (range (R.F i j)).neg_mem (R.ideal i j x z)

theorem anti (i j : I) (x y : A j) :
    R.F i j ((B j).op x y) = (B i).op (R.F i j y) (R.F i j x) := by
  rw [R.shared]
  apply Form.ext (Q i)
  intro z
  rw [R.adj,R.adj,R.cyclic,R.cyclic j _ (R.F j i (R.F i j y)),R.remove]
  exact (R.erase j i (R.ideal _ _ _ _) _).symm

theorem one_side (i j : I) (x : A j) (y : A i) :
    (B i).op (R.F i j x) y = R.F i j ((B j).op (R.F j i y) x) := by
  rw [R.anti,R.remove]

end Flow
end Holant.Cartan
