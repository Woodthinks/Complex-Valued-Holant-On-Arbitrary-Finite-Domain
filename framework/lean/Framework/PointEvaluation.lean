import Framework.PointLaws
import Framework.Transfer
import Holant.Structure

/-! Specializing the entries commutes with a rectangular change of basis and with the evaluation of every finite wiring. The place is independent of the input wiring. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace Holant.Framework.AlgebraicPoint
open Bond Structure
variable {D L I : Type} [Fintype D] {r : I → ℕ} (p : Place)
variable (F : Alphabet D)

theorem eval {V E B : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Wiring r V E B) {f g : (i : I) → Tensor D (r i)}
    (z : ∀ i x, Rel p (f i x) (g i x)) (y : B → D) :
    Rel p (G.eval f y) (G.eval g y) := by
  unfold Wiring.eval Wiring.term
  exact Rel.sum fun _ => Rel.prod fun _ => z _ _

omit [Fintype D] in
theorem original (i : Fin F.count) (x : Fin (F.arity i) → D) :
    Rel p (F.entry i x) (F.entry i x) := known p (F.algebraic i x)

theorem ordinary [DecidableEq D] {B : Type} (H : Diagram F B) (x : B → D) :
    Rel p (H.eval x) (H.eval x) := by
  apply eval p H.graph (f := F.table) (g := F.table)
  rintro (_|i) z
  · apply known
    rw [Alphabet.table]
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  exact original p F i z

theorem entries {X Y : Matrix D L ℂ} (u : ∀ i j, Rel p (X i j) (Y i j))
    (i : Fin F.count) (x : Fin (F.arity i) → L) :
    Rel p (change F.entry X i x) (change F.entry Y i x) := by
  unfold change
  exact Rel.sum fun _ => (original p F _ _).mul (Rel.prod fun _ => u _ _)

theorem matrix [Fintype L] (X : Matrix D L ℂ) :
    ∃ (q : Place) (Y : Matrix D L ℂ), ∀ i j, Rel q (X i j) (Y i j) := by
  obtain ⟨q,k⟩ := place (fun a : D × L => X a.1 a.2)
  choose g h using fun i j => assign q (k (i,j))
  exact ⟨q,Matrix.of g,h⟩

end Holant.Framework.AlgebraicPoint
