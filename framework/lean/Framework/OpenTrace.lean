import Framework.FreeEnds
import Framework.Insertion

/-! Exact trace interpretation of a marked edge. The cut matrix is an actual binary transfer. Pairing any two ordinary matrices uses one closed query. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Framework.OpenEdge
open Matrix Bond Observed Structure

variable {D V E : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem trace_pair (M : Matrix D D ℂ) (H : Diagram F Bool) :
    trace (M*(bend H)ᵀ)=test H.eval (Systems.toTable M) := by
  unfold trace
  simp only [diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (Equiv.boolArrowEquivProd D)
  intro w
  have e : bend H (w false) (w true)=H.eval w :=
    congrFun (Systems.table_eq H.eval) w
  change H.eval w*M (w false) (w true)=M (w false) (w true)*bend H (w false) (w true)
  rw [mul_comm,e]

variable [Fintype E] [DecidableEq E] [Fintype V]
variable (G : Wiring F.arity V E Empty)

theorem realize (e : E) (W : Diagram F Bool) (u : W.eval=Systems.toTable 1) :
    cut (weight G F.entry) (fun _ => 1) e=(bend (free G e W))ᵀ := by
  apply trace_ext
  intro M
  rw [trace_pair,cut,Matrix.mul_sum,trace_sum]
  unfold test free
  simp only [Glue.install_eval,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (words e)
  intro w
  rw [exposed,u,Matrix.mul_smul,trace_smul,Matrix.trace_mul_comm,Matrix.trace_single_mul,
    one_smul,smul_eq_mul]
  rw [Finset.prod_subtype (p := fun i => i≠e) (Finset.univ.erase e) (by simp)]
  rfl

theorem ordinary (e : E) :
    cut (weight G F.entry) (fun _ => 1) e ∈ Structure.ordinary F := by
  obtain ⟨W,w⟩ := Systems.wire F
  rw [realize G e W w]
  exact Structure.ordinary_transpose ⟨_,rfl⟩

end Holant.Framework.OpenEdge
