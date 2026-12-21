import Framework.JointPoint

/-! A strict split remains available with algebraic data, with unchanged oracle diagrams and no increase in either state count or query count. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace Holant.Framework.AlgebraicPoint
open Bond Structure Sliding
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

theorem split {k : ℕ} (z : Split F k) :
    ∃ (n : Bool → ℕ) (Y : ∀ i, Matrix D (Fin (n i)) ℂ),
      n true=k ∧ n true+n false=Fintype.card D ∧
      (∀ i, 0 < n i ∧ n i < Fintype.card D) ∧
      (∀ i x y, IsAlgebraic ℚ (Y i x y)) ∧
      (∀ i j w, IsAlgebraic ℚ (change F.entry (Y i) j w)) ∧
      ∃ b ≤ Fintype.card D ^ 2, ∃ (W : Diagram F Bool)
        (H : Fin b → Diagram F Bool) (d : Bool → Fin b → ℂ),
        W.eval=Systems.toTable 1 ∧ (∀ j i, IsAlgebraic ℚ (d j i)) ∧ Separation F Y W H d := by
  obtain ⟨n,X,a,l,t,b,h,W,H,c,w,s⟩ := z
  obtain ⟨p,Y,d,y,r⟩ := joint X c
  have u (i) := entries p F (y i)
  refine ⟨n,Y,a,l,t,fun i j k => (y i j k).algebraic,fun i j x => (u i j x).algebraic,
    b,h,W,H,d,w,fun i j => (r i j).algebraic,?_,?_⟩
  · intro V E _ _ _ _ _ G q
    apply (eval p G (original p F) Empty.elim).congr _ (s G q).1
    exact Rel.sum fun i => eval p G (u i) Empty.elim
  intro V E _ _ _ _ _ G q e j
  apply (eval p G (u j) Empty.elim).congr _ ((s G q).2 e j)
  exact Rel.sum fun i => (r j i).mul (ordinary p F _ Empty.elim)

end Holant.Framework.AlgebraicPoint
