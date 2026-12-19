import Holant.EmpiricalMoment

/-! A finite list for fitting on two sets of bounded size. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight.Empirical
open Finset
open scoped Classical
variable {D X Y : Type} [Fintype X] [Fintype Y]
  {U : Submodule ℝ (D → ℝ)} {a : X → D} {b : Y → D} {z w : D → ℝ}

def possible (U : Submodule ℝ (D → ℝ)) (a : X → D) (b : Y → D) (i : X) : Set ℂ :=
  {r | ∃ z, Fits U a b z ∧ r = ↑(Real.exp (z (a i)))}

theorem finite_possible (U : Submodule ℝ (D → ℝ)) (a : X → D) (b : Y → D) (i : X) :
    (possible U a b i).Finite := by
  apply Set.Subsingleton.finite
  rintro x ⟨z,hz,rfl⟩ y ⟨w,hw,rfl⟩
  exact congrArg Complex.ofReal (hz.agree hw i)

def list (B : Set (Submodule ℝ (D → ℝ))) (d k : ℕ) : Set ℂ :=
  ⋃ U ∈ B, ⋃ n : Fin (d+1), ⋃ t : Fin (k+1), ⋃ a : Fin n.val → D,
    ⋃ b : Fin t.val → D, ⋃ i, possible U a b i

theorem finite_list [Fintype D] {B : Set (Submodule ℝ (D → ℝ))} (hb : B.Finite) (d k : ℕ) :
    (list B d k).Finite :=
  hb.biUnion fun U _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion (finite_possible U _ _)

theorem Fits.mem {B : Set (Submodule ℝ (D → ℝ))} {d k : ℕ}
    (h : Fits U a b z) (hu : U ∈ B) (hx : Fintype.card X ≤ d) (hy : Fintype.card Y ≤ k)
    (i : X) : (Real.exp (z (a i)) : ℂ) ∈ list B d k := by
  let e := Fintype.equivFin X
  let f := Fintype.equivFin Y
  unfold list
  simp only [Set.mem_iUnion]
  exact ⟨U,hu,⟨_,Nat.lt_succ_of_le hx⟩,⟨_,Nat.lt_succ_of_le hy⟩,
    a ∘ e.symm,b ∘ f.symm,e i,z,h.reindex e.symm f.symm,by simp⟩

end Holant.Weight.Empirical
