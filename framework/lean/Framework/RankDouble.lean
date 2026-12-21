import Framework.Serial
import Framework.Summands
import Holant.ResidueIdempotent

/-! Rectangular and square realification. The rank identity uses an
inner inverse and the trace of a projector, so it also covers rank zero. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification
open Matrix
variable {D E L : Type}

def Phi (A : Matrix D E ℂ) : Matrix (D × Bool) (E × Bool) ℝ :=
  Matrix.of fun i j => phi (A i.1 j.1) i.2 j.2

theorem Phi_mul [Fintype E] (A : Matrix D E ℂ) (B : Matrix E L ℂ) :
    Phi (A*B) = Phi A * Phi B := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Phi,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,map_sum,map_mul,
    Matrix.sum_apply]

theorem Phi_trace [Fintype D] (A : Matrix D D ℂ) :
    trace (Phi A) = 2 * (trace A).re := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => trace_block (A i i)

theorem rank_factor {K : Type} [Field K] [Fintype D] [Fintype E]
    {A : Matrix D E K} {B : Matrix E D K} (h : A*B*A=A) : (A*B).rank = A.rank := by
  refine le_antisymm (Matrix.rank_mul_le_left _ _) ?_
  have r := Matrix.rank_mul_le_left (A*B) A
  rwa [h] at r

theorem Phi_rank [Fintype D] [Fintype E] (A : Matrix D E ℂ) :
    (Phi A).rank = 2 * A.rank := by
  classical
  obtain ⟨B,h⟩ := FiniteAction.generalized_inverse A
  have r : Phi A * Phi B * Phi A = Phi A := by rw [← Phi_mul,← Phi_mul,h]
  have he := Phi_trace (A*B)
  rw [Phi_mul,Oracle.Chart.idempotent_trace _ (by rw [← Matrix.mul_assoc,r]),
    Oracle.Chart.idempotent_trace _ (by rw [← Matrix.mul_assoc,h]),
    rank_factor r,rank_factor h,Complex.natCast_re] at he
  exact_mod_cast he

def sign (b : Bool) : ℝ := if b then -1 else 1
def J (D : Type) [DecidableEq D] : Matrix (D × Bool) (D × Bool) ℝ :=
  diagonal fun p => sign p.2

theorem J_sq (D : Type) [Fintype D] [DecidableEq D] : J D * J D = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : i=j <;> cases a <;> cases b <;>
    simp [J,Matrix.one_apply,h,sign]

theorem transpose [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (A : Matrix D E ℂ) : (Phi A)ᵀ * J D = J E * Phi Aᵀ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [J,Phi,sign,phi,block]

def signedBlock [Fintype D] [DecidableEq D] (A : Matrix D E ℂ) := J D * Phi A

theorem signed_mul [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]
    (A : Matrix D E ℂ) (B : Matrix E L ℂ) :
    signedBlock A * J E * signedBlock B = signedBlock (A*B) := by
  rw [signedBlock,signedBlock,signedBlock,Phi_mul,← Matrix.mul_assoc _ (J E),
    Matrix.mul_assoc (J D * Phi A) (J E) (J E),J_sq,Matrix.mul_one,Matrix.mul_assoc]

end Holant.Framework.Realification
