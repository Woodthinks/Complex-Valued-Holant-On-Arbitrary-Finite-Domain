import Framework.ProjectionQuery
import Mathlib.LinearAlgebra.Vandermonde

/-! The first s powers supply a common list of s actual diagrams. Its inverse Vandermonde coefficients recover every component even when one marker scalar vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure
variable {D : Type} [Fintype D] [DecidableEq D] {s : ℕ} (F : Alphabet D)
variable (P : Fin s → Matrix D D ℂ)
variable (A : Matrix D D ℂ) (c : Fin s → ℂ)
variable (eigen : ∀ i, P i*A=c i • P i)
include eigen

theorem powers (i : Fin s) (k : ℕ) : P i*A^k=(c i)^k • P i := by
  induction k with
  | zero => simp
  | succ k u =>
    rw [pow_succ,pow_succ,← Matrix.mul_assoc,u,Matrix.smul_mul,eigen,mul_smul]

theorem scalars (p : Orthogonal P) (h : Resolves F.entry P)
    (a : A ∈ Structure.ordinary F) (u : Function.Injective c) :
    ∃ (W : Diagram F Bool) (H : Fin s → Diagram F Bool),
      W.eval=Systems.toTable 1 ∧ (∀ i, bend (H i)=A^i.val) ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty) (e : E), Realification.Connected G → ∀ j,
        value (weight G F.entry) (fun _ => P j)=
          ∑ i, (vandermonde c)⁻¹ i j * (OpenEdge.query G e W (H i)).eval Empty.elim := by
  obtain ⟨W,w⟩ := Systems.wire F
  have d (i : Fin s) : A^i.val ∈ Structure.ordinary F := (ordinaryMonoid F).pow_mem a _
  choose H r using d
  refine ⟨W,H,w,r,?_⟩
  intro V E _ _ _ _ _ G e t j
  simp only [OpenEdge.one_edge G e w,r,mark G F.entry P p h t e
    (c := fun i => c i ^ _) (fun i => powers P A c eigen i _),Finset.mul_sum]
  rw [Finset.sum_comm]
  have l := Matrix.mul_nonsing_inv (vandermonde c)
    (IsUnit.mk0 _ (Matrix.det_vandermonde_ne_zero_iff.mpr u))
  have y (i : Fin s) : (∑ k : Fin s, (vandermonde c)⁻¹ k j * c i^k.val)=(1 : Matrix _ _ ℂ) i j := by
    simpa [Matrix.mul_apply,Matrix.vandermonde_apply,mul_comm] using
      congrArg (fun M => M i j) l
  simp only [← mul_assoc,← Finset.sum_mul,y,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end Holant.Framework.DirectSum
