import Framework.AlgebraicDrop

/-! The same algebraic point simultaneously specializes both smaller alphabets and all coefficients used in the common recovery experiment. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
noncomputable section
namespace Holant.Framework.AlgebraicPoint
open Bond Structure
variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)
variable {n : Bool → ℕ} {b : ℕ}

omit [DecidableEq D] in
theorem joint (X : ∀ i, Matrix D (Fin (n i)) ℂ) (c : Bool → Fin b → ℂ) :
    ∃ (p : Place) (Y : ∀ i, Matrix D (Fin (n i)) ℂ) (d : Bool → Fin b → ℂ),
      (∀ i x y, Rel p (X i x y) (Y i x y)) ∧ (∀ i j, Rel p (c i j) (d i j)) := by
  let v := Sum.elim (fun a : Σ i, D × Fin (n i) => X a.1 a.2.1 a.2.2)
    (fun a : Bool × Fin b => c a.1 a.2)
  obtain ⟨p,h⟩ := place v
  have e (i : Bool) (x : D) (y : Fin (n i)) : X i x y ∈ p.R := h (.inl ⟨i,x,y⟩)
  choose g u using fun i x y => assign p (e i x y)
  have l (i : Bool) (j : Fin b) : c i j ∈ p.R := h (.inr (i,j))
  choose d t using fun i j => assign p (l i j)
  exact ⟨p,fun i => Matrix.of (g i),d,u,t⟩

structure Separation (X : ∀ i, Matrix D (Fin (n i)) ℂ)
    (W : Diagram F Bool) (H : Fin b → Diagram F Bool) (c : Bool → Fin b → ℂ) : Prop where
  forward : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (G : Wiring F.arity V E Empty), Realification.Connected G →
    G.eval F.entry Empty.elim=∑ i, G.eval (change F.entry (X i)) Empty.elim
  recover : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (G : Wiring F.arity V E Empty), Realification.Connected G →
    ∀ (e : E) (j : Bool), G.eval (change F.entry (X j)) Empty.elim=
      ∑ i, c j i * (OpenEdge.query G e W (H i)).eval Empty.elim

end Holant.Framework.AlgebraicPoint
