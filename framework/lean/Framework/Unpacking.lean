import Framework.UnpackValue
import Framework.OmitIdentities

/-! Every use of the word tables reduces to a data instance. Loose circles in the word space contribute its size before expansion, while circles through letter identities remain in the data instance. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Plans

variable {D I : Type} {m : ℕ} {F : Alphabet D}
variable [Fintype I] [Fintype D] [DecidableEq D] (A : I → Box F m)

theorem backward (k : ∀ i, (A i).vertices ≤ m) (G : Instance (alphabet A)) :
    Holant.partition G=0 ∨ ∃ (H : Instance F) (n : ℕ), H.size ≤ m*G.size ∧ n ≤ G.edges ∧
      Holant.partition G=(Fintype.card (Word D m) : ℂ)^n * Holant.partition H := by
  obtain ⟨v,b,n,T,u,s,t⟩ := FreeLoops.normalize (alphabet A) G
  let d := (Fintype.equivFin I).symm
  let w := decode (sizes A) d T
  have a : T.eval (alphabet A).entry Empty.elim=
      (wiring w).eval (fun i => (A i).entry) Empty.elim :=
    decoded (sizes A) d T (fun i => (A i).entry)
  rw [t,a]
  rcases reduce A w k with z|⟨H,c,y⟩
  · exact Or.inl (by rw [z,mul_zero])
  refine Or.inr ⟨H,n,?_,by omega,by rw [y]⟩
  rw [Fintype.card_fin,Fintype.card_fin,← mul_add] at c
  exact c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add u (by omega)))

end Holant.Framework.Packing
