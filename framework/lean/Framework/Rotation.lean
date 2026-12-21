import Framework.Generation
import Framework.Moment
import Framework.TwinLanguage

/-! An algebraic orthogonal change acts simultaneously on all open diagrams and on their projective directions. The underlying graph can be kept literally the same up to its dependent arity type. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Frames

variable {D B : Type} [Fintype D] [DecidableEq D]
structure Motion (D : Type) [Fintype D] [DecidableEq D] where
  U : Matrix D D ℂ
  iso : U*Uᵀ=1
  alg : ∀ i j, IsAlgebraic ℚ (U i j)

namespace Motion
variable (A : Motion D) (F : Alphabet D)

def twist : Alphabet D where
  count := F.count
  arity := F.arity
  entry i := act A.U (F.entry i)
  algebraic i y := IsIntegral.isAlgebraic (IsIntegral.sum _ fun x _ =>
    (F.algebraic i x).isIntegral.mul (IsIntegral.prod _ fun j _ => (A.alg (x j) (y j)).isIntegral))

theorem degree : F.degree=(A.twist F).degree := by funext i;cases i <;> rfl

theorem inputs : (A.twist F).table=Twin.relabel (A.degree F) (Bond.change F.table A.U) := by
  rw [← changed F A.iso]
  funext i x
  cases i <;> rfl

def move (G : Diagram F B) : Diagram (A.twist F) B :=
  ⟨G.vertices,G.edges,Twin.regrade (A.degree F) G.graph⟩

theorem surjective : Function.Surjective (A.move (B := B) F) := by
  intro H
  refine ⟨⟨H.vertices,H.edges,(Twin.regrade (A.degree F)).symm H.graph⟩,?_⟩
  exact congrArg (Diagram.mk H.vertices H.edges) ((Twin.regrade (A.degree F)).apply_symm_apply H.graph)

variable [Fintype B] [DecidableEq B]

theorem diagram (G : Diagram F B) :
    (A.move F G).eval=act A.U G.eval := by
  unfold Diagram.eval
  rw [inputs]
  exact (Twin.regrade_eval _ G.graph _).trans (open_map G.graph A.iso F.table)

theorem ordinary (f : Table D B) :
    f ∈ (actual (A.twist F)).val B ↔ ∃ g ∈ (actual F).val B, act A.U g=f := by
  have z : act A.U (0 : Table D B)=0 := by funext x;simp [act]
  have t (c : ℂ) (g : Table D B) : act A.U (c • g)=c • act A.U g := by
    funext x
    simp [act,mul_assoc,Finset.mul_sum]
  constructor
  · rintro (rfl|⟨H,c,rfl⟩)
    · exact ⟨0,(actual F).property.zero _,z⟩
    obtain ⟨G,rfl⟩ := A.surjective F H
    refine ⟨_,Or.inr ⟨G,c,rfl⟩,?_⟩
    rw [t,A.diagram]
  rintro ⟨_,(rfl|⟨G,c,rfl⟩),rfl⟩
  · rw [z]; exact (actual _).property.zero _
  right
  exact ⟨A.move F G,c,by rw [t,A.diagram]⟩

end Motion

end Holant.Framework.Systems
