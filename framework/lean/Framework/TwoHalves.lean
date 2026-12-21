import Framework.Orientations
import Framework.Isometry

/-! Two complementary null idempotents resolve the identity. Expanding the resulting sum independently on each edge gives the oriented contraction formula. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))

variable [DecidableEq D]

omit [Fintype L] in
theorem complementary {M : Matrix D D ℂ} (p : M*M=M)
    (u : M*Mᵀ=0) (v : Mᵀ*M=0) (n : 2*M.rank=Fintype.card D) : M+Mᵀ=1 := by
  have t := congrArg Matrix.transpose p
  rw [transpose_mul] at t
  have e : IsIdempotentElem (M+Mᵀ) := by
    unfold IsIdempotentElem
    rw [add_mul,mul_add,mul_add,u,v,p,t,add_zero,zero_add]
  have z : trace (1-(M+Mᵀ))=0 := by
    rw [trace_sub,trace_add,trace_transpose,Oracle.Chart.idempotent_trace M p,
      trace_one,← n,Nat.cast_mul,Nat.cast_ofNat,two_mul,sub_self]
  exact (sub_eq_zero.mp (idempotent_of_trace_zero e.one_sub z)).symm

theorem distribute (M : Matrix D D ℂ) (k : M+Mᵀ=1) :
    G.eval f Empty.elim=∑ s : E → Bool, value (weight G f) (arrow M s) := by
  rw [as_bonds]
  unfold value
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum]
  let g (e : E) (b : Bool) := (if b then Mᵀ else M) (w (e,false)) (w (e,true))
  have z (e : E) : (1 : Matrix D D ℂ) (w (e,false)) (w (e,true))=∑ b, g e b := by
    rw [← k,Fintype.sum_bool,Matrix.add_apply,add_comm];rfl
  simp only [z,Fintype.prod_sum]
  rfl

def piece (X Y : Matrix D L ℂ) (s : E → Bool) :=
  (indexed G).eval (labels G f (letter X Y ∘ face s)) Empty.elim

theorem orientation {M : Matrix D D ℂ} (p : M*M=M)
    (u : M*Mᵀ=0) (v : Mᵀ*M=0) (n : 2*M.rank=Fintype.card D)
    {X Y : Matrix D L ℂ} (h : X*Yᵀ=M) :
    G.eval f Empty.elim=∑ s : E → Bool, piece G f X Y s := by
  rw [distribute G f M (complementary p u v n)]
  simp only [piece,directed,h]

end Holant.Framework.Incidence
