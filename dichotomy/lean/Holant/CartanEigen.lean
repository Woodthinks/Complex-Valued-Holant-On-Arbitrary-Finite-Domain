import Holant.CartanPair

/-! An eigenline of the anticommutator and an involution. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Brackets
open LinearMap Module
open scoped RealInnerProductSpace Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L M : Submodule ℝ E} {U T : E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem Stable.complement (hl : Stable T L) (ht : T.IsSymmetric) :
    Stable T Lᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← ht]
  exact (L.mem_orthogonal x).mp hx _ (hl y hy)

theorem inside (hle : L ≤ M) (hlt : ¬ M ≤ L) : M ⊓ Lᗮ ≠ ⊥ := by
  intro he
  apply hlt
  have hx : L ⊔ (M ⊓ Lᗮ) = M := by
    apply le_antisymm (sup_le hle inf_le_left)
    intro x hx
    have hy : x ∈ L ⊔ Lᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
    exact Submodule.mem_sup.mpr ⟨_,hu,v,⟨by simpa using M.sub_mem hx (hle hu),hv⟩,rfl⟩
  rw [he,sup_bot_eq] at hx
  exact hx.ge

theorem select_pair (hs : U.IsSymmetric) (ht : T.IsSymmetric)
    (hu : ∀ x, U (U x) = x) (hU : Stable U M) (hT : Stable T M) (hm : M ≠ ⊥) :
    ∃ (x : E) (a e : ℝ), x ∈ M ∧ x ≠ 0 ∧ U x = e • x ∧
      U (T x) = a • x - e • T x ∧ e*e = 1 := by
  let F := U ∘ₗ T + T ∘ₗ U
  have hf : F.IsSymmetric := by
    intro x y
    change ⟪U (T x) + T (U x), y⟫ = ⟪x, U (T y) + T (U y)⟫
    rw [inner_add_left,inner_add_right,hs,ht,ht,hs,add_comm]
  have hp (x : E) : F (U x) = U (F x) := by
    change U (T (U x)) + T (U (U x)) = U (U (T x) + T (U x))
    rw [map_add,hu,hu,add_comm]
  have hF : Stable F M := fun x hx => M.add_mem (hU _ (hT x hx)) (hT _ (hU x hx))
  let G := F.restrict (fun {x} hx => hF x hx)
  have hg : G.IsSymmetric := fun x y => hf x.val y.val
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hm
  let i : Fin (finrank ℝ M) := ⟨0,finrank_pos⟩
  obtain ⟨z,hz,hz0⟩ := (hg.hasEigenvalue_eigenvalues rfl i).exists_hasEigenvector
  have hz' : (z : E) ≠ 0 := fun e => hz0 (Subtype.ext e)
  let a : ℝ := hg.eigenvalues rfl i
  have he : F z = a • (z : E) := congrArg Subtype.val (End.mem_eigenspace_iff.mp hz)
  have step (x : E) (e : ℝ) (hx : U x = e • x) (ha : F x = a • x) :
      U (T x) = a • x - e • T x := by
    change U (T x) + T (U x) = _ at ha
    rw [hx,map_smul] at ha
    exact eq_sub_iff_add_eq.mpr ha
  by_cases h : U z + z = 0
  · have h1 : U z = (-1 : ℝ) • (z : E) := by simpa using eq_neg_of_add_eq_zero_left h
    exact ⟨z,a,-1,z.property,hz',h1,step _ _ h1 he,by norm_num⟩
  have h1 : U (U z + z) = (1 : ℝ) • (U z + z) := by rw [map_add,hu,one_smul,add_comm]
  exact ⟨_,a,1,M.add_mem (hU _ z.property) z.property,h,h1,step _ _ h1
    (by rw [map_add,hp,he,map_smul,smul_add]),one_mul _⟩

end Holant.Cartan.Brackets
