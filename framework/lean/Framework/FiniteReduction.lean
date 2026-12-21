import Framework.DimensionTree

/-! Strong induction by state count for the reachable-space and sliding-algebra reductions. At every leaf the reachable space is full and the common self-adjoint sliding algebra is scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.DescentTree
open Sliding AlgebraicPoint
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable (pos : ∀ i, 0<F.arity i) (e : ∀ i, Even (F.arity i))
include pos e

theorem bounded (h : ℕ) (v : Fintype.card D ≤ h) : Tree F h := by
  induction h using Nat.strong_induction_on generalizing D with
  | h h ih =>
    rcases unfold_step F pos e with ⟨r,s⟩|q|⟨k,z⟩
    · exact Tree.residual F r s h
    · obtain ⟨m,Y,t,a,l,p⟩ := smaller F q
      cases h with
      | zero => omega
      | succ h =>
        apply Tree.compress F Y t a l p
        exact ih h (Nat.lt_succ_self _) (Child F Y l) pos e (by rw [Fintype.card_fin];omega)
    obtain ⟨n,Y,_,size,t,a,l,b,d,W,H,c,w,g,p⟩ := AlgebraicPoint.split F z
    cases h with
    | zero => have := t true;omega
    | succ h =>
      apply Tree.divide F Y size t a l d W H c w g p
      intro i
      exact ih h (Nat.lt_succ_self _) (Child F (Y i) (l i)) pos e
        (by rw [Fintype.card_fin];have := t i;omega)

theorem finite : Tree F (Fintype.card D) := bounded F pos e _ le_rfl

end Holant.Framework.DescentTree
