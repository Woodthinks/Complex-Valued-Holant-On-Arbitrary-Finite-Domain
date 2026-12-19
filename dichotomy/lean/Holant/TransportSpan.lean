import Holant.TransportRay

/-! The canonical tests recover every point evaluation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Transport.System
open LinearMap Module
open scoped RealInnerProductSpace Classical

variable {C : Type} {E : C → Type} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, InnerProductSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)]
    (S : System E) {a b : C}

abbrev Index (a : C) := {P : E a →ₗ[ℝ] E a // S.Projection P}

def sector (χ : S.Index a → ℝ) := ⨅ P, End.eigenspace P.1 (χ P)

theorem sectors (a : C) :
    ⨆ χ : S.Index a → ℝ, S.sector χ = ⊤ :=
  LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute
    (T := fun P : S.Index a => P.1) (fun P => P.2.symmetric)
    (fun P Q _ => P.2.commute Q.2)

variable {S} {χ : S.Index a → ℝ} {x y : E a}

theorem scalar (h : x ∈ S.sector χ) (P : S.Index a) : P.1 x = χ P • x :=
  End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp h P)

theorem one_or_zero (h : x ∈ S.sector χ) (hn : x ≠ 0) (P : S.Index a) :
    χ P = 1 ∨ χ P = 0 := by
  have h' : (χ P - 1) • χ P • x = 0 := by
    rw [sub_smul,one_smul,← scalar h P,← map_smul,← scalar h P,P.2.2.2,sub_self]
  simpa [smul_eq_zero,hn,sub_eq_zero] using h'

theorem joint_of_mem (h : x ∈ S.sector χ) (hn : x ≠ 0) : S.Joint x := by
  intro P hp
  let Q : S.Index a := ⟨P,hp⟩
  have e : P x = χ Q • x := scalar h Q
  rcases one_or_zero h hn Q with h1|h0
  · exact Or.inr (by rw [e,h1,one_smul])
  exact Or.inl (by rw [e,h0,zero_smul])

theorem in_sector (h : x ∈ S.sector χ) (hn : x ≠ 0) (hs : S.Same x y) :
    y ∈ S.sector χ := by
  apply (Submodule.mem_iInf _).mpr
  intro P
  apply End.mem_eigenspace_iff.mpr
  rcases one_or_zero h hn P with h1|h0
  · rw [h1,one_smul]
    exact (hs _ P.2).2 (by rw [scalar h P,h1,one_smul])
  rw [h0,zero_smul]
  exact (hs _ P.2).1 (by rw [scalar h P,h0,zero_smul])

theorem test (r : E a) (χ : S.Index a → ℝ)
    (hn : (S.sector χ).starProjection r ≠ 0) :
    S.Ray r ((S.sector χ).starProjection r) := by
  have h : (S.sector χ).starProjection r ∈ S.sector χ :=
    ((S.sector χ).orthogonalProjectionOnto r).2
  refine ⟨hn,joint_of_mem h hn,fun y hy => ?_⟩
  have ort := (S.sector χ).starProjection_inner_eq_zero r y (in_sector h hn hy)
  exact (sub_eq_zero.mp (by rwa [inner_sub_left] at ort)).symm

theorem recover {r t : E a}
    (h : ∀ x, S.Ray r x ∨ S.Ray t x → ⟪r,x⟫ = ⟪t,x⟫) : r = t := by
  let z := r - t
  have orth (χ : S.Index a → ℝ) (u : E a) (hu : u = r ∨ u = t) :
      ⟪z,(S.sector χ).starProjection u⟫ = 0 := by
    by_cases he : (S.sector χ).starProjection u = 0
    · rw [he,inner_zero_right]
    rw [show z = r - t from rfl,inner_sub_left,sub_eq_zero]
    apply h
    rcases hu with rfl|rfl
    · exact Or.inl (test _ _ he)
    exact Or.inr (test _ _ he)
  have claim (χ : S.Index a → ℝ) : (S.sector χ).starProjection z = 0 := by
    have he := (S.sector χ).starProjection_inner_eq_zero z ((S.sector χ).starProjection z)
      ((S.sector χ).orthogonalProjectionOnto z).2
    rw [inner_sub_left,sub_eq_zero] at he
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← he,show (S.sector χ).starProjection z = _ from map_sub (S.sector χ).starProjection r t,inner_sub_right,orth χ r (.inl rfl),
      orth χ t (.inr rfl),sub_self]
  have incl : (⊤ : Submodule ℝ (E a)) ≤ (Submodule.span ℝ {z})ᗮ := by
    rw [← S.sectors a]
    apply iSup_le
    intro χ y hy
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simpa only [claim χ,sub_zero] using (S.sector χ).starProjection_inner_eq_zero z y hy
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (incl (show z ∈ (⊤ : Submodule ℝ (E a)) from Submodule.mem_top)
    z (Submodule.subset_span (Set.mem_singleton z))))

end Holant.Transport.System
