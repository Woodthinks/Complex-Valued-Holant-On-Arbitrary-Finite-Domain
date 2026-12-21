import Framework.ContextReplacement

/-! Models with a common ordered list of arities may have different state sets. A pattern records only the wiring and the labels, including the equality wire. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Observed
open Glue

variable {k : ℕ} {r : Fin k → ℕ} {D A B C : Type}

structure Model (r : Fin k → ℕ) (D : Type) where
  entry : (i : Fin k) → Structure.Tensor D (r i)
  algebraic : ∀ i x, IsAlgebraic ℚ (entry i x)

def model (F : Alphabet D) : Model F.arity D := ⟨F.entry,F.algebraic⟩

def shape (r : Fin k → ℕ) : Alphabet Unit := ⟨k,r,fun _ => 0,fun _ _ => isAlgebraic_zero⟩
abbrev Pattern (r : Fin k → ℕ) (B : Type) := Diagram (shape r) B

namespace Model
variable (M : Model r D)
def labels : Alphabet D := ⟨k,r,M.entry,M.algebraic⟩

def mark : Pattern r A ≃ Diagram M.labels A where
  toFun G := ⟨G.vertices,G.edges,cast (by rfl') G.graph⟩
  invFun G := ⟨G.vertices,G.edges,cast (by rfl') G.graph⟩
  left_inv _ := by rfl'
  right_inv _ := by rfl'

variable [Fintype D] [DecidableEq D]

def read (G : Pattern r A) := (M.mark G).eval

theorem read_rename (G : Pattern r A) (e : A ≃ B) (x : B → D) :
    M.read (rename G e) x=M.read G (x ∘ e) := by
  unfold read
  rw [show M.mark (rename G e)=rename (M.mark G) e by rfl',eval_rename]

theorem read_join [Fintype A] [DecidableEq A] (G : Pattern r (A ⊕ B)) (H : Pattern r (A ⊕ C)) :
    M.read (join G H)=Spaces.pair (M.read G) (M.read H) := by
  unfold read
  rw [show M.mark (join G H)=join (M.mark G) (M.mark H) by rfl']
  exact funext fun x => eval_join (M.mark G) (M.mark H) x

theorem read_mem (G : Pattern r A) : M.read G ∈ Spaces.on M.labels A := Spaces.diagram _

def close [Fintype A] (G H : Pattern r A) : Pattern r Empty :=
  let e := (Equiv.sumEmpty A Empty).symm
  rename (join (rename G e) (rename H e)) (Equiv.sumEmpty Empty Empty)

theorem read_close [Fintype A] [DecidableEq A] (G H : Pattern r A) :
    M.read (close G H) Empty.elim=test (M.read G) (M.read H) := by
  rw [close,read_rename,read_join]
  apply Finset.sum_congr rfl
  intro z _
  rw [read_rename,read_rename]
  rfl

end Model

end Holant.Framework.Observed
