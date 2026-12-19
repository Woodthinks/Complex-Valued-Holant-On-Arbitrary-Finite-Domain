import Holant.MachineScanLabels

/-! One-incidence flattenings of a projected tensor and its dual. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


variable {X : Type} [Fintype X] {v : Place K}
  {f g : X → v.A} {x : X → ℂ} {E : Channel.Op X} {T : Matrix X X K}

def flat {O : Type} (w : X ≃ A × B) (f : X → O) : Matrix A B O :=
  Matrix.of fun i j => f (w.symm (i,j))

omit [Fintype A] [Fintype B] in
theorem project_map {O L : Type} [CommRing O] [CommRing L] (φ : O →+* L)
    (w : X ≃ A × B) (M : Matrix X X O) (h : X → O) :
    (flat w (M *ᵥ h)).map φ = flat w (M.map φ *ᵥ (φ ∘ h)) := by
  ext i j
  simp [flat,Matrix.mulVec,dotProduct]

omit [Fintype A] [Fintype B] in
theorem project_opposite (w : X ≃ A × B) (a : Eᴴ = E) :
    (flat w (E *ᵥ x))ᴴ = (flat w (Eᵀ *ᵥ star x))ᵀ := by
  have h : E.map (starRingEnd ℂ) = Eᵀ := congrArg Matrix.transpose a
  have e := project_map (starRingEnd ℂ) w E x
  rw [h] at e
  exact congrArg Matrix.transpose e

omit [Fintype A] [Fintype B] in
theorem project_along (w : X ≃ A × B) (a : Eᴴ = E) (t : Along v E T)
    (hf : v.A.subtype ∘ f = x) (hg : v.A.subtype ∘ g = star x) :
    Along v (flat w (E *ᵥ x)) (flat w (T *ᵥ (v.reduce ∘ f))) ∧
    Along v (flat w (E *ᵥ x))ᴴ (flat w (Tᵀ *ᵥ (v.reduce ∘ g)))ᵀ := by
  obtain ⟨M,r,rfl⟩ := t
  refine ⟨⟨flat w (M *ᵥ f),by rw [project_map,r,hf],project_map ..⟩,
    (flat w (Mᵀ *ᵥ g))ᵀ,?_,?_⟩
  · rw [project_opposite w a]
    have j := project_map v.A.subtype w Mᵀ g
    rw [hg] at j
    rw [← r]
    exact congrArg Matrix.transpose j
  exact congrArg Matrix.transpose (project_map v.reduce w Mᵀ g)

variable [DecidableEq A]

theorem project_range (w : X ≃ A × B) (a : Eᴴ = E) (t : Along v E T)
    (hf : v.A.subtype ∘ f = x) (hg : v.A.subtype ∘ g = star x)
    (r : Replay.regular (Filtration.ReplayOp.Good v)
      (flat w (E *ᵥ x) * (flat w (E *ᵥ x))ᴴ)) {M : Channel.Op A}
    (p : SupportOf (flat w (E *ᵥ x) * (flat w (E *ᵥ x))ᴴ) M) :
    ∃ N, Along v M N ∧ Range (flat w (T *ᵥ (v.reduce ∘ f))) N := by
  obtain ⟨u,z⟩ := project_along w a t hf hg
  exact range_exists u z r p

end Holant.Oracle.Chart.Images
