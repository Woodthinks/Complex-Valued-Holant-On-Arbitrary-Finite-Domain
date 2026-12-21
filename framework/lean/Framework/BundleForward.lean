import Framework.QuerySupply

/-! A single basis of the image of a symmetric idempotent works for every input graph. Any jointly available representative of the same observable class supplies the queries. The scalar is recovered once per edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Spaces Systems Observed

variable {D B I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
variable {F : Alphabet D} {r : I → ℕ} (G : Wiring r V E Empty)
variable (H : (i : I) → Diagram F (Fin (r i) × B))

def Reconstruction {L : Type} [Fintype L] (U : Matrix (B → D) L ℂ) (k w : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (C : J → Diagram F Empty) (b : J → ℂ),
    Fintype.card J ≤ k ∧
    (∀ j, (C j).vertices ≤ (∑ v, (H (G.label v)).vertices)+Fintype.card E*w) ∧
    G.eval (change (labels H) U) Empty.elim=∑ j, b j * (C j).eval Empty.elim

theorem forward {P Q : Op D B} {c : ℂ} (a : unbend P ∈ on F _) (b : unbend Q ∈ on F _)
    (h : Seen F (unbend P) (c • unbend Q)) {L : Type} [Fintype L]
    (U : Matrix (B → D) L ℂ) (e : U*Uᵀ=P) {k w : ℕ}
    (s : Supply F Q (Fintype.card E) k w) : Reconstruction G H U k w := by
  obtain ⟨J,l,f,y,n,r,t⟩ := s.query
  refine ⟨J,l,fun j => Query.fill _ (f j) (context G H),
    fun j => c^Fintype.card E * y j,n,fun j => ?_,?_⟩
  · rw [Query.fill_size,vertices]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (r j)) _
  rw [transfer,e]
  change result G H P=_
  rw [substitute G H a (Q := c • Q) ((on F _).smul_mem c b) h,scale,marked,t,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem reduce {P Q : Op D B} {c : ℂ} (p : P*P=P) (s : Pᵀ=P)
    (a : unbend P ∈ on F _) (b : unbend Q ∈ on F _)
    (h : Seen F (unbend P) (c • unbend Q)) :
    ∃ U : Matrix (B → D) (Fin P.rank) ℂ, U*Uᵀ=P ∧ Uᵀ*U=1 ∧
    ∀ {I V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      {r : I → ℕ} (G : Wiring r V E Empty) (H : (i : I) → Diagram F (Fin (r i) × B))
      {k w : ℕ}, Supply F Q (Fintype.card E) k w → Reconstruction G H U k w := by
  obtain ⟨U,z,v⟩ := Visible.orthogonal_factor p s
  exact ⟨U,z,v,fun G H => forward G H a b h U z⟩

end Holant.Framework.BundledEdges
