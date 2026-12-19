import Holant.MachineStack

/-!
# Product changes of coordinates on stacked systems

A conjugation on a physical index acts on the matrix index by
the product of the original and the dual changes. It therefore
preserves the two-sided structure needed for the second push.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Stack
open Matrix
open scoped Kronecker
variable {k X Y : Type} [Field k] [Fintype X] [Fintype Y]

def action (U V : Matrix X X k) := U ⊗ₖ Vᵀ
variable {U V : Matrix X X k} {S T : Matrix Y Y k}

theorem vector_change (D : Matrix (X × Y) (X × Y) k) :
    vector ((U ⊗ₖ S) * D * (V ⊗ₖ T)) =
      (action U V ⊗ₖ action S T) *ᵥ vector D := by
  funext t
  simp only [vector,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm,← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv pair _ _ (fun p => ?_)
  change (U t.1.1 p.1.1 * V p.1.2 t.1.2) * (S t.2.1 p.2.1 * T p.2.2 t.2.2) *
      D (p.1.1,p.2.1) (p.1.2,p.2.2) =
    (U t.1.1 p.1.1 * S t.2.1 p.2.1) * D (p.1.1,p.2.1) (p.1.2,p.2.2) *
      (V p.1.2 t.1.2 * T p.2.2 t.2.2)
  ac_rfl

variable [DecidableEq X] [DecidableEq Y]

theorem inv (uv : U * V = 1) : action U V * action V U = 1 := by
  rw [action,action,← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,uv,
    Matrix.transpose_one,Matrix.one_kronecker_one]

variable {J W : Matrix (Doubled X Y) (Doubled X Y) k}

theorem aligned (uv : U * V = 1) (st : S * T = 1)
    (along : ∀ D, vector D ∈ LinearMap.range J.mulVecLin ↔
      vector ((U ⊗ₖ S) * D * (V ⊗ₖ T)) ∈ LinearMap.range W.mulVecLin) :
    LinearMap.range W.mulVecLin =
      LinearMap.range ((action U V ⊗ₖ action S T) * J).mulVecLin := by
  have m (v) : v ∈ LinearMap.range J.mulVecLin ↔
      (action U V ⊗ₖ action S T) *ᵥ v ∈ LinearMap.range W.mulVecLin := by
    have a := along (table v)
    rw [vector_change] at a
    exact a
  ext v
  constructor
  · intro hv
    have a : (action U V ⊗ₖ action S T) *ᵥ ((action V U ⊗ₖ action T S) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec,← Matrix.mul_kronecker_mul,inv uv,inv st,
        Matrix.one_kronecker_one,Matrix.one_mulVec]
    obtain ⟨w,hw⟩ := (m ((action V U ⊗ₖ action T S) *ᵥ v)).mpr (by rwa [a])
    refine ⟨w,?_⟩
    change J *ᵥ w = _ at hw
    rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec,hw,a]
  · rintro ⟨w,rfl⟩
    rw [Matrix.mulVecLin_apply,← Matrix.mulVec_mulVec]
    exact (m _).mp ⟨w,rfl⟩

theorem related (uv : U * V = 1) (vu : V * U = 1) (st : S * T = 1) (ts : T * S = 1)
    (along : ∀ D, vector D ∈ LinearMap.range J.mulVecLin ↔
      vector ((U ⊗ₖ S) * D * (V ⊗ₖ T)) ∈ LinearMap.range W.mulVecLin)
    (D : Matrix (X × X) (X × X) k) :
    Pushed W (action U V * D * action V U) ↔ Pushed J D := by
  rw [Pushed.same (aligned uv st along)]
  have t := Pushed.equivalent (F := J) (D := D) (inv uv) (inv vu) (inv st) (inv ts)
    (P := 1) (Q := 1) (Matrix.one_mul _)
  rwa [Matrix.mul_one] at t

end Holant.Oracle.Chart.Stack
