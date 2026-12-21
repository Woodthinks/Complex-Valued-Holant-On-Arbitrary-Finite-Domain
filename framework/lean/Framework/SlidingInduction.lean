import Framework.ChainCompression

/-! Strict domain descent from an arbitrary nonzero self-adjoint sliding nilpotent, with an explicit state count and a single matrix for all branching components. -/
set_option autoImplicit false
set_option maxHeartbeats 1260000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Bond Structure
variable {L I : Type} [Fintype L] [DecidableEq L] {r : I → ℕ}
variable (f : (i : I) → Tensor L (r i)) (A : Matrix L L ℂ)

def Preserves (n : ℕ) (Y : Matrix L (Fin n) ℂ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Wiring r V E Empty), Branch G →
    G.eval f Empty.elim=G.eval (change f Y) Empty.elim

theorem descent (s : Aᵀ=A) (z : IsNilpotent A) (t : A≠0)
    (h : ∀ i, 2 ≤ r i → Slides A (f i)) :
    ∃ (n : ℕ) (Y : Matrix L (Fin n) ℂ),
      n<Fintype.card L ∧ n+2*A.rank=Fintype.card L+(A^2).rank ∧ Preserves f n Y := by
  obtain ⟨D,d,q,J,U,R,u,v,a⟩ := chains A z
  obtain ⟨n,Y,b,k⟩ := shorter J U R u v a s f h
  have e : A.rank=(shift J).rank := by simpa using power_ranks U R u v a 1
  have w : shift J≠0 := by
    intro c
    apply t
    rw [← Matrix.mul_one A,← u,← Matrix.mul_assoc,a,c,Matrix.mul_zero,Matrix.zero_mul]
  refine ⟨n,Y,?_,?_,k⟩
  · rw [dimensions U R u v,b]
    exact decreases J w
  rw [dimensions U R u v,b,e,power_ranks U R u v a]
  exact dimension J

omit [DecidableEq L] in
theorem vanishes {Y : Matrix L (Fin 0) ℂ} (u : Preserves f 0 Y)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Wiring r V E Empty) (k : Branch G) : G.eval f Empty.elim=0 := by
  obtain ⟨p⟩ := occupied G k
  rw [u G k,Wiring.eval]
  apply Finset.sum_eq_zero
  exact fun x _ => Fin.elim0 (x p.1)

end Holant.Framework.Sliding
