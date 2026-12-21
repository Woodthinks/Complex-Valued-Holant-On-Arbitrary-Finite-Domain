import Framework.BundleForward
import Framework.Orientations
import Framework.Symmetric

/-! Every rank factorization gives a directed simulation on the rank-many states. For a symmetric transfer one common change of coordinates realizes the ordinary compressed problem. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Incidence

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

def Answers (z : ℂ) (k w : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (C : J → Diagram F Empty) (b : J → ℂ),
    Fintype.card J ≤ k ∧
    (∀ j, (C j).vertices ≤ (∑ v, (H (G.label v)).vertices)+Fintype.card E*w) ∧
    z=∑ j, b j * (C j).eval Empty.elim

variable {M : Op D B} {k w : ℕ} {L : Type} [Fintype L]

theorem answer (h : Supply F M (Fintype.card E) k w) :
    Answers G H (result G H M) k w := by
  obtain ⟨J,l,f,c,t,u,e⟩ := h.query
  refine ⟨J,l,fun i => Query.fill _ (f i) (context G H),c,t,fun j => ?_,?_⟩
  · rw [Query.fill_size,vertices]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (u j)) _
  rw [marked,e]

theorem oriented (X Y : Matrix (B → D) L ℂ) (a : X*Yᵀ=M)
    (h : Supply F M (Fintype.card E) k w) (s : E → Bool) :
    Answers G H ((indexed G).eval
      (Incidence.labels G (labels H) (letter X Y ∘ face s)) Empty.elim) k w := by
  rw [directed,a,reorient]
  exact answer (orient G s) H h

theorem rank_factor (M : Op D B) :
    ∃ X Y : Matrix (B → D) (Fin M.rank) ℂ, X*Yᵀ=M ∧
      ∀ k w, Supply F M (Fintype.card E) k w → ∀ s : E → Bool,
        Answers G H ((indexed G).eval
          (Incidence.labels G (labels H) (letter X Y ∘ face s)) Empty.elim) k w := by
  obtain ⟨X,Y,_,_,e,_,_⟩ := Rank.factor M
  exact ⟨X,Y,e.symm,fun _ _ => oriented G H X Y e.symm⟩

theorem symmetric_factor (h : Mᵀ=M) :
    ∃ U : Matrix (B → D) (Fin M.rank) ℂ, U*Uᵀ=M ∧
      ∀ k w, Supply F M (Fintype.card E) k w → Reconstruction G H U k w := by
  obtain ⟨U,a,_⟩ := Rank.symmetric h
  refine ⟨U,a,fun k w u => ?_⟩
  change Answers G H (G.eval (change (labels H) U) Empty.elim) k w
  rw [transfer,a]
  exact answer G H u

end Holant.Framework.BundledEdges
