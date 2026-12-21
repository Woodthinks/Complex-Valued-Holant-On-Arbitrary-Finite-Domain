import Framework.Rotation

/-! The projective binary monoid transforms by orthogonal similarity. A scalar binary image is preserved exactly. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems.Motion
open Matrix Frames

variable {D : Type} [Fintype D] [DecidableEq D] (A : Motion D)

theorem similarity (M : Matrix D D ℂ) : act A.U (toTable M)=toTable (A.Uᵀ*M*A.U) := by
  funext x
  rw [act,← (Equiv.boolArrowEquivProd D).symm.sum_comp,Fintype.sum_prod_type,toTable,Matrix.mul_assoc]
  simp only [toTable,Matrix.mul_apply,transpose_apply,Fintype.prod_bool,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change M i j * (A.U j (x true)*A.U i (x false))=_
  ring

theorem ortho : A.Uᵀ*A.U=1 :=
  (mul_eq_one_comm_of_card_eq D D ℂ rfl).mp A.iso

theorem one (a : ℂ) : act A.U (toTable (a • 1))=toTable (a • 1) := by
  rw [A.similarity,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,A.ortho]

theorem binary (F : Alphabet D) (N : Matrix D D ℂ) :
    N ∈ binaries (actual (A.twist F)) ↔ ∃ M ∈ binaries (actual F), A.Uᵀ*M*A.U=N := by
  change toTable N ∈ (actual (A.twist F)).val Bool ↔ _
  rw [A.ordinary]
  constructor
  · rintro ⟨g,m,h⟩
    let M := Matrix.of fun i j => g (fun b => if b then j else i)
    have s : toTable M=g := table_eq _
    refine ⟨M,show toTable M ∈ (actual F).val Bool from s.symm ▸ m,?_⟩
    have z := A.similarity M
    rw [s,h] at z
    ext i j
    exact congrFun z.symm (fun b => if b then j else i)
  rintro ⟨M,m,rfl⟩
  exact ⟨_,m,A.similarity M⟩

theorem preserves (F : Alphabet D)
    (p : ∀ M ∈ binaries (actual F), ∃ c : ℂ, M=c • 1) :
    binaries (actual (A.twist F))=binaries (actual F) := by
  ext N
  rw [A.binary]
  constructor
  · rintro ⟨M,m,rfl⟩
    obtain ⟨c,rfl⟩ := p _ m
    rwa [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,A.ortho]
  intro m
  obtain ⟨c,rfl⟩ := p _ m
  exact ⟨_,m,by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,A.ortho]⟩

end Holant.Framework.Systems.Motion
