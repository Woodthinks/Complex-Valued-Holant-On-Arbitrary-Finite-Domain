import Framework.BundleTests
import Framework.WordQueries

/-! Flattening the marked occurrences yields the common query interface for arbitrary graph sizes. Vertex count is exact before the marked gadgets are inserted. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Observed Matrix Spaces Systems Bond

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

def places : E × (B × Bool) ≃ Fin (Fintype.card E) × (B × Bool) :=
  Equiv.prodCongr (Fintype.equivFin E) (Equiv.refl _)

def context : Query.Context F B (Fintype.card E) Empty :=
  Glue.rename (diagram G H) (places.trans (Equiv.sumEmpty _ Empty).symm)

omit [DecidableEq V] [Fintype D] [DecidableEq D] [DecidableEq E] [Fintype B] [DecidableEq B] in
theorem vertices : (context G H).vertices=∑ v, (H (G.label v)).vertices := cost G H

theorem marked (P : Op D B) :
    result G H P=Query.result (context G H) P Empty.elim := by
  rw [← test_result,swap]
  apply Fintype.sum_equiv (Equiv.arrowCongr places (Equiv.refl D))
  intro z
  rw [context,Glue.eval_rename]
  let w : Fin (Fintype.card E) × (B × Bool) → D := z ∘ places.symm
  have l : (Sum.elim w (Empty.elim : Empty → D)) ∘
      (places.trans (Equiv.sumEmpty _ Empty).symm)=z := by
    funext p
    change z (places.symm (places p))=_
    rw [Equiv.symm_apply_apply]
  change (diagram G H).eval z * repeatOn E (unbend P) z=
    (diagram G H).eval (Sum.elim w Empty.elim ∘ (places.trans (Equiv.sumEmpty _ Empty).symm)) *
      ∏ i, P (fun j => w (i,j,false)) (fun j => w (i,j,true))
  rw [l]
  apply congrArg ((diagram G H).eval z * ·)
  unfold repeatOn
  apply Fintype.prod_equiv (Fintype.equivFin E)
  intro i
  simp [w,places,unbend]

end Holant.Framework.BundledEdges
