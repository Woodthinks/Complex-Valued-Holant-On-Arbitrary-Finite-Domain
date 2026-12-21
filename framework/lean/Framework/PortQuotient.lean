import Framework.PortCoordinates

/-! Factoring the restricted Gram matrix realizes the quotient by the radical. The graph identity holds for every wiring on the same labels, including isolated nullary occurrences. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.PortSpan
open Matrix Module Bond Structure

variable {D L I : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {r : I → ℕ} (f : (i : I) → Tensor D (r i))

def EqualOnGraphs {L : Type} [Fintype L] (g : (i : I) → Tensor L (r i)) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Wiring r V E Empty),
    G.eval f Empty.elim=G.eval g Empty.elim

omit [DecidableEq D] [DecidableEq L] in
theorem agree_factor {R : Type} [Fintype R] (X : Matrix D L ℂ)
    (Y : Matrix L R ℂ) (p : Y*Yᵀ=Xᵀ*X) (g : (i : I) → Tensor L (r i))
    (z : change g Xᵀ=f) : EqualOnGraphs f (change g Y) := by
  intro V E _ _ _ G
  rw [← z,transfer,transfer,p,transpose_transpose]

abbrev dimension := finrank ℂ (columns f)

theorem quotient :
    ∃ (X : Matrix D (Fin (dimension f)) ℂ) (P : Matrix (Fin (dimension f)) D ℂ)
      (Y : Matrix (Fin (dimension f)) (Fin (Xᵀ*X).rank) ℂ),
      P*X=1 ∧ LinearMap.range X.mulVecLin=columns f ∧ Y*Yᵀ=Xᵀ*X ∧
      (∀ z, Yᵀ *ᵥ z=0 ↔ Xᵀ *ᵥ (X *ᵥ z)=0) ∧
      (Xᵀ*X).rank ≤ dimension f ∧ EqualOnGraphs f (change f (Pᵀ*Y)) := by
  obtain ⟨X,P,a,b,c⟩ := basis (columns f)
  have t : (Xᵀ*X)ᵀ=Xᵀ*X := by rw [transpose_mul,transpose_transpose]
  obtain ⟨Y,h,J,k⟩ := Rank.symmetric t
  refine ⟨X,P,Y,a,b,h,radical X Y J h k,by simpa using (Xᵀ*X).rank_le_card_width,?_⟩
  rw [← BundledEdges.twice]
  exact agree_factor f X Y h _ (supported f X P c)

theorem shrink (h : columns f ≠ ⊤) :
    ∃ n < Fintype.card D, ∃ U : Matrix D (Fin n) ℂ, EqualOnGraphs f (change f U) := by
  obtain ⟨X,P,Y,_,_,_,_,l,e⟩ := quotient f
  have lt := Submodule.finrank_lt h
  rw [Module.finrank_pi] at lt
  exact ⟨_,lt_of_le_of_lt l lt,_,e⟩

end Holant.Framework.PortSpan
