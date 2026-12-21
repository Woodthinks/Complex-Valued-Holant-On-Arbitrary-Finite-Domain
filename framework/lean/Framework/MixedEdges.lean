import Framework.JointWords
import Framework.RankQuery

/-! A different word can be installed on every edge of an arbitrary wiring. The size of the resulting ordinary diagram is the sum of the sizes of the vertex and edge gadgets. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

variable (Z : E → Cut.Open F B)

def fill :=
  Glue.install Z (Glue.rename (diagram G H) (Equiv.sumEmpty _ Empty).symm)

omit [DecidableEq D] [Fintype D] [DecidableEq B] [DecidableEq E] [DecidableEq V] in
theorem fill_size :
    (fill G H Z).vertices=(∑ v, (H (G.label v)).vertices)+∑ i, (Z i).vertices := by
  unfold fill Glue.install
  change (Glue.join _ _).vertices=_
  rw [Glue.vertices,← cost,← (Glue.gather_size Z).1]
  rfl

theorem fill_eval :
    (fill G H Z).eval Empty.elim=value (weight G (labels H)) (Cut.transfer ∘ Z) := by
  rw [fill,Glue.install_eval]
  apply Fintype.sum_equiv unpack
  intro z
  rw [Glue.eval_rename,show (Sum.elim z Empty.elim) ∘ (Equiv.sumEmpty _ Empty).symm=z from rfl,
    opened]
  apply congrArg (weight G (labels H) (unpack z) * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply,Cut.transfer,Matrix.of_apply]
  apply congrArg (Z i).eval
  funext p
  rcases p with ⟨b,_|_⟩ <;> rfl

variable {A T : Type} [Fintype A] [Fintype T] [DecidableEq T]
variable (f : A → Cut.Open F B)

def budget (B D E : Type) [Fintype D] [Fintype B] [DecidableEq B] [Fintype E] :=
  Query.allowance (B → D) (Fintype.card E)

def size (N : ℕ) := (budget B D E+1)*N

end Holant.Framework.BundledEdges
