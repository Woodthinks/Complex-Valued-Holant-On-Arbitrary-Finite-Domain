import Framework.HalfEquivalence

/-! Two directions with a single choice of bases and sign templates for a fixed finite list of gadgets. -/
set_option autoImplicit false
set_option maxHeartbeats 1340000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Incidence Realification

variable {A D B L : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable [Fintype A] [Fintype L] [DecidableEq L]
variable {F : Alphabet D} (f : A → Cut.Open F B)
variable {X Y : Matrix (B → D) L ℂ} {C R M : Op D B}

theorem equivalence {I : Type} {r : I → ℕ}
    (H : (i : I) → Diagram F (Fin (r i) × B))
    (u : M*Mᵀ=0) (w : Mᵀ*M=0) (n : 2*M.rank=Fintype.card (B → D))
    (b : X*Yᵀ=M) (k : Yᵀ*X=1) (e : M ∈ available f) (et : Mᵀ ∈ available f)
    (c : C ∈ available f) (d : R ∈ available f) (s : Cᵀ=C)
    (x : IsUnit (Yᵀ*C*Y)) (y : IsUnit (Xᵀ*R*X)) (a : Alternatives (labels H) X Y) :
    ∃ (U W : Matrix (B → D) L ℂ) (p : Template r), U*Wᵀ=M ∧
    ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Wiring r V E Empty),
      (∀ z : E × Bool → Bool, Answers G H ((indexed G).eval
        (Incidence.labels G (labels H) (letter U W ∘ z)) Empty.elim)
        ((budget B D E)^4) (size (B := B) (D := D) (E := E) (baseCost f))) ∧
      (Connected G → ∀ v : V, (candidates G p v).card ≤ 2 ∧
        G.eval (labels H) Empty.elim=
          ∑ z ∈ candidates G p v, piece G (labels H) U W z) := by
  subst M
  obtain ⟨P,m,i,t⟩ := common_basis f k e et c d s x y
  obtain ⟨p,j⟩ := covers _ _ _ a
  have l : X*Yᵀ*(X*Yᵀ)=X*Yᵀ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc X Yᵀ,k,Matrix.mul_one]
  refine ⟨_,_,p,i,?_⟩
  intro V E _ _ _ _ G
  exact ⟨t G H,fun g v => ⟨Incidence.length G p v,two_terms G H l u w n p j g v i m⟩⟩

end Holant.Framework.BundledEdges
