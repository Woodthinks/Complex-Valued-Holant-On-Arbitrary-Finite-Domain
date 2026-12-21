import Framework.PatternChange
import Framework.PatternRecovery
import Framework.JointQueries

/-! Under the two return tests every sign pattern on the compressed labels is an ordinary simulation using four colors of edges. The size bound uses only the original generator list. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Incidence

variable {A D B L : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable [Fintype A] [Fintype L] [DecidableEq L]
variable {F : Alphabet D} (f : A → Cut.Open F B)
variable {X Y : Matrix (B → D) L ℂ} {C R : Op D B}

def available := Query.generated (Cut.transfer ∘ f)

theorem common_basis (k : Yᵀ*X=1) (e : X*Yᵀ ∈ available f) (et : (X*Yᵀ)ᵀ ∈ available f)
    (c : C ∈ available f) (d : R ∈ available f)
    (s : Cᵀ=C) (u : IsUnit (Yᵀ*C*Y)) (v : IsUnit (Xᵀ*R*X)) :
    ∃ P : Matrix L L ℂ, IsUnit P ∧ (X*P)*(Y*P⁻¹ᵀ)ᵀ=X*Yᵀ ∧
    ∀ {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {r : I → ℕ} (G : Wiring r V E Empty) (H : (i : I) → Diagram F (Fin (r i) × B))
      (a : E × Bool → Bool),
    Answers G H ((indexed G).eval
        (Incidence.labels G (labels H) (letter (X*P) (Y*P⁻¹ᵀ) ∘ a)) Empty.elim)
      ((budget B D E)^4) (size (B := B) (D := D) (E := E) (baseCost f)) := by
  obtain ⟨P,z,t,m⟩ := four (S := available f) (Rows.total_saturated _) k e et c d s u v
  refine ⟨P,z,t,?_⟩
  intro I V E _ _ _ _ r G H a
  let U := letter (X*P) (Y*P⁻¹ᵀ)
  let T := fun p : Bool × Bool => U p.1*(U p.2)ᵀ
  have b := joint_queries G H f (fun j => (a (j,false),a (j,true))) T (fun p => m _ _)
  rw [Incidence.exchange]
  rw [Fintype.card_prod,Fintype.card_bool] at b
  exact b

end Holant.Framework.BundledEdges
