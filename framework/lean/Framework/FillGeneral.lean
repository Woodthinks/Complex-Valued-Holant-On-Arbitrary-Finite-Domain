import Framework.FillReverse
import Framework.OmitIdentities

/-! Accounting for bare equality cycles before decoding the listed vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Filling
open Plans SignLayer OddLift

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q]
variable [DecidableEq D] [DecidableEq R] [DecidableEq Q]
variable (F : Alphabet D) (t : Tags F → ℕ) (e : Index (Option D) R ≃ Q)

theorem route (G : Instance (target F t e)) :
    ∃ (v m n : ℕ) (A : Wiring (target F t e).arity (Fin v) (Fin m) Empty),
      v ≤ G.vertices ∧ m+n ≤ G.edges ∧
      (¬ correct F t e A → Holant.partition G=0) ∧
      (correct F t e A → ∃ H : Instance F, H.size ≤ v+m ∧
        Holant.partition G=(Fintype.card Q : ℂ)^n *
          ((2:ℂ)^components (wiring (view F t e A)) * Holant.partition H)) := by
  obtain ⟨v,m,n,A,tv,u,b⟩ := FreeLoops.normalize (target F t e) G
  refine ⟨v,m,n,A,tv,u,fun k => ?_,fun k => ?_⟩
  · rw [b,rejected _ _ _ _ k,mul_zero]
  obtain ⟨H,r,y⟩ := accepted F t e A k
  simp only [Fintype.card_fin] at r
  exact ⟨H,r,by rw [b,y]⟩

theorem backward (G : Instance (target F t e)) :
    Holant.partition G=0 ∨ ∃ (H : Instance F) (n c : ℕ),
      H.size ≤ G.size ∧ n+c ≤ G.size ∧
        Holant.partition G=(Fintype.card Q : ℂ)^n * ((2:ℂ)^c * Holant.partition H) := by
  obtain ⟨v,m,n,A,tv,u,a,b⟩ := route F t e G
  by_cases h : correct F t e A
  · obtain ⟨H,k,y⟩ := b h
    refine Or.inr ⟨H,n,_,?_,?_,y⟩
    · unfold Diagram.size at *
      omega
    have bnd := bound (wiring (view F t e A))
    rw [Fintype.card_fin] at bnd
    unfold Diagram.size
    omega
  exact Or.inl (a h)

end Holant.Framework.Filling
