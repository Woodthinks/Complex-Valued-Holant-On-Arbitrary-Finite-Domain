import Framework.BundleInstances

/-! Contracting a common operator on every open edge is an opposite test on a parallel family. Thus a representative of its observable class can be used simultaneously on all edges. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Observed Matrix Spaces Systems Bond

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

abbrev Op (D B : Type) := Matrix (B → D) (B → D) ℂ

def result (P : Op D B) := value (weight G (labels H)) (fun _ => P)

theorem test_result (P : Op D B) :
    test (repeatOn E (unbend P)) (diagram G H).eval=result G H P := by
  rw [swap]
  apply Fintype.sum_equiv unpack
  intro z
  rw [opened]
  rfl

theorem substitute {P Q : Op D B} (a : unbend P ∈ on F _) (b : unbend Q ∈ on F _)
    (h : Seen F (unbend P) (unbend Q)) :
    result G H P=result G H Q := by
  rw [← test_result,← test_result]
  exact replicate F _ _ E a b h _ (Spaces.diagram _)

omit [DecidableEq V] in
theorem scale (P : Op D B) (c : ℂ) :
    result G H (c • P)=c^Fintype.card E * result G H P := by
  simp only [result,value,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Holant.Framework.BundledEdges
