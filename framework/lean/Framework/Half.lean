import Framework.Primary
import Framework.Factor

/-! A non-torsion eigenvalue ratio gives two disjoint nonzero
primary idempotents, at least one of rank at most half the domain size. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Face
open Matrix Module Holant.Interpolation Difference
variable {D : Type} [Fintype D] [DecidableEq D] {T : Matrix D D ℂ}

theorem idempotent (T : Matrix D D ℂ) (H : Set ℂ) :
    matrix T H * matrix T H = matrix T H := by
  unfold matrix
  rw [← LinearMap.toMatrix'_mul]
  exact congrArg LinearMap.toMatrix' (Submodule.isIdempotentElem_projection (complement T.toLin' H))

theorem disjoint {H G : Set ℂ} (e : Disjoint H G) (T : Matrix D D ℂ) :
    matrix T H * matrix T G = 0 := by
  let A : End ℂ (D → ℂ) := T.toLin'
  have le : part A G ≤ part A Hᶜ := by
    unfold part
    exact iSup_mono' (fun i => ⟨i, iSup_mono' fun hi =>
      ⟨fun hj => Set.disjoint_left.mp e hj hi,le_rfl⟩⟩)
  have eq : proj A H * proj A G = 0 := by
    apply LinearMap.ext
    intro x
    exact Submodule.projection_apply_right (complement A H)
      ⟨_,le (Submodule.projection_apply_mem (complement A G) x)⟩
  change LinearMap.toMatrix' (proj A H) * LinearMap.toMatrix' (proj A G) = _
  rw [← LinearMap.toMatrix'_mul,eq,map_zero]

theorem positive {H : Set ℂ} (e : ∃ u ∈ modes T.toLin', u ∈ H) : 0 < (matrix T H).rank := by
  obtain ⟨u,hu,hh⟩ := e
  obtain ⟨x,hx⟩ := ((mem_modes _).mp hu).1.exists_hasEigenvector
  have q := proj_mem T.toLin' H hh (End.eigenspace_le_maxGenEigenspace hx.1)
  by_contra! z
  have hz := (Rank.zero_iff _).mp (Nat.eq_zero_of_le_zero z)
  have eq := congrArg Matrix.toLin' hz
  rw [matrix,Matrix.toLin'_toMatrix',map_zero] at eq
  rw [eq,LinearMap.zero_apply] at q
  exact hx.2 q.symm

theorem small (unit : IsUnit T) (h : ¬ Spectral.Periodic T) :
    ∃ P : Matrix D D ℂ, P*P=P ∧ 0 < P.rank ∧ 2*P.rank ≤ Fintype.card D ∧
      tab P ∈ cone (Set.range fun k : ℕ => tab (T^k)) := by
  obtain ⟨H,G,a,b,e,x,y⟩ := opposite h
  have z := Matrix.rank_add_rank_le_card_of_mul_eq_zero (disjoint e T)
  rcases le_total (matrix T H).rank (matrix T G).rank with c|c
  · exact ⟨_,idempotent T H,positive x,by omega,project unit a⟩
  · exact ⟨_,idempotent T G,positive y,by omega,project unit b⟩

end Holant.Framework.Face
