import Framework.ProfileInduction
import Framework.Sample

/-! Every finite submatrix of a connection matrix factors through the quotient. Evaluation on a spanning family of diagrams gives an injective coordinate system on that quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed.Model
open Module Spaces

variable {k : ℕ} {r : Fin k → ℕ} {D A : Type}
variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] (M : Model r D)

def measure {I : Type} (R : I → Pattern r A) : M.Q A →ₗ[ℂ] (I → ℂ) :=
  LinearMap.pi fun i => (LinearMap.proj (R i)).comp
    ((M.connection A).subtype.comp (M.identify A).toLinearMap)

def grid {I J : Type} (R : I → Pattern r A) (C : J → Pattern r A) :
    Matrix I J ℂ := Matrix.of fun i j => M.column (C j) (R i)

theorem grid_rank {I J : Type} [Fintype J] (R : I → Pattern r A) (C : J → Pattern r A) :
    (M.grid R C).rank ≤ finrank ℂ (M.Q A) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (LinearMap.finrank_range_le (M.measure R))
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨M.state (C j),rfl⟩

def dual (x : on M.labels A) : M.Q A →ₗ[ℂ] ℂ :=
  (LinearMap.ker (Letters.probe M.labels A)).liftQ
    ((LinearMap.proj x).comp (Letters.probe M.labels A)) (LinearMap.ker_le_ker_comp _ _)

theorem measure_injective {n : ℕ} (G : Fin n → Pattern r A)
    (h : ∀ q : M.Q A, ∃ c : Fin n → ℂ, ∑ i, c i • M.state (G i)=q) :
    Function.Injective (M.measure G) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro q v
  obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective _ q
  apply (separates M.labels x).mpr
  intro H
  obtain ⟨K,rfl⟩ := M.mark.surjective H
  rw [swap]
  change M.dual x (M.state K)=0
  obtain ⟨c,k⟩ := h (M.state K)
  rw [← k,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  change c i • test (M.read (G i)) x.val=0
  rw [swap,show test x.val (M.read (G i))=0 from congrFun v i,smul_zero]

end Holant.Framework.Observed.Model
