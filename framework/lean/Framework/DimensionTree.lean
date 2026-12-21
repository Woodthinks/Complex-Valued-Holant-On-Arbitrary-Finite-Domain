import Framework.AlgebraicSplit

/-! A finite proof tree of algebraic alphabets. Its budget is an upper bound on branch length. Every nonterminal node carries the two graph identities needed on branching components or a common list of recovery diagrams. -/
set_option autoImplicit false
set_option maxHeartbeats 1220000
noncomputable section
namespace Holant.Framework.DescentTree
open Matrix Structure Bond Sliding AlgebraicPoint
inductive Tree : ∀ {D : Type} [Fintype D] [DecidableEq D], Alphabet D → ℕ → Prop where
  | residual {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
      (reached : reachable F.entry=⊤) (scalar : Scalar F) (h : ℕ) : Tree F h
  | compress {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
      {m : ℕ} (Y : Matrix D (Fin m) ℂ) (t : m<Fintype.card D)
      (a : ∀ i j, IsAlgebraic ℚ (Y i j))
      (l : ∀ i x, IsAlgebraic ℚ (change F.entry Y i x))
      (p : Preserves F.entry m Y) {h : ℕ} (u : Tree (Child F Y l) h) :
      Tree F (h+1)
  | divide {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
      {n : Bool → ℕ} (Y : ∀ i, Matrix D (Fin (n i)) ℂ)
      (sizes : n true+n false=Fintype.card D)
      (t : ∀ i, 0 < n i ∧ n i < Fintype.card D)
      (a : ∀ i x y, IsAlgebraic ℚ (Y i x y))
      (l : ∀ i j w, IsAlgebraic ℚ (change F.entry (Y i) j w))
      {b : ℕ} (bound : b ≤ Fintype.card D ^ 2) (W : Diagram F Bool)
      (H : Fin b → Diagram F Bool) (d : Bool → Fin b → ℂ)
      (w : W.eval=Systems.toTable 1) (z : ∀ i j, IsAlgebraic ℚ (d i j))
      (p : AlgebraicPoint.Separation F Y W H d) {h : ℕ}
      (u : ∀ i, Tree (Child F (Y i) (l i)) h) : Tree F (h+1)

theorem unfold_step {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
    (pos : ∀ i, 0<F.arity i) (e : ∀ i, Even (F.arity i)) :
    (reachable F.entry=⊤ ∧ Scalar F) ∨ Drop F ∨ ∃ k, Split F k := by
  by_cases r : reachable F.entry=⊤
  · rcases Sliding.exit F pos e with a|a
    · exact .inl ⟨r,a⟩
    exact .inr a
  obtain ⟨m,t,X,_,p⟩ := Reached.descent F.entry r
  exact .inr (.inl ⟨m,X,t,p⟩)

end Holant.Framework.DescentTree
