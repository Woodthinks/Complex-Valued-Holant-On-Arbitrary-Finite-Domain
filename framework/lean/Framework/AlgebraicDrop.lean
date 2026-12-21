import Framework.PointEvaluation
import Framework.ReachedReduction

/-! Each one-child compression has an algebraic realization of exactly the same size, with its entire family of graph identities. The resulting alphabet can be used as a new input. -/
set_option autoImplicit false
set_option maxHeartbeats 1210000
noncomputable section
namespace Holant.Framework.AlgebraicPoint
open Matrix Sliding Structure Bond
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable {n : ℕ}

def Child (Y : Matrix D (Fin n) ℂ) (h : ∀ k x, IsAlgebraic ℚ (change F.entry Y k x)) :
    Alphabet (Fin n) where
  count := F.count
  arity := F.arity
  entry := change F.entry Y
  algebraic := h

omit [DecidableEq D] in
theorem preserve {X : Matrix D (Fin n) ℂ} (z : Preserves F.entry n X) :
    ∃ (Y : Matrix D (Fin n) ℂ) (h : ∀ i x, IsAlgebraic ℚ (change F.entry Y i x)),
      (∀ i j, IsAlgebraic ℚ (Y i j)) ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty), Branch G →
        G.eval F.entry Empty.elim=G.eval (Child F Y h).entry Empty.elim := by
  obtain ⟨p,Y,u⟩ := matrix X
  have h := entries p F u
  refine ⟨Y,fun i x => (h i x).algebraic,fun i j => (u i j).algebraic,?_⟩
  intro V E _ _ _ G k
  exact (eval p G (original p F) Empty.elim).congr (eval p G h Empty.elim) (z G k)

omit [DecidableEq D] in
theorem smaller (z : Drop F) :
    ∃ (m : ℕ) (Y : Matrix D (Fin m) ℂ), m<Fintype.card D ∧
      (∀ i j, IsAlgebraic ℚ (Y i j)) ∧
      (∀ k x, IsAlgebraic ℚ (change F.entry Y k x)) ∧ Preserves F.entry m Y := by
  obtain ⟨m,X,t,p⟩ := z
  obtain ⟨Y,h,u,v⟩ := preserve F p
  exact ⟨m,Y,t,u,h,v⟩

end Holant.Framework.AlgebraicPoint
