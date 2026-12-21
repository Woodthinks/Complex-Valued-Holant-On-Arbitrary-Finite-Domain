import Framework.ComplementFrame

/-! The quotient map is the transpose of the chosen frame. On the reached space it is surjective, with kernel the radical of the restricted bilinear form. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Module
variable {D : Type} [Fintype D] [DecidableEq D]
variable {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)

theorem available (W : Submodule ℂ (D → ℂ)) :
    ∃ n ≤ finrank ℂ W, Nonempty (Frame W n) := by
  obtain ⟨X,R,g,m,p⟩ := PortSpan.basis W
  obtain ⟨Y,h,C,k⟩ := Rank.symmetric
    (show (Xᵀ*X)ᵀ=Xᵀ*X by rw [transpose_mul,transpose_transpose])
  refine ⟨_,by simpa using (Xᵀ*X).rank_le_card_width,
    ⟨⟨X*R,X*Cᵀ,?_,?_,?_,gram X Y C h k,capture X Y C h k R⟩⟩⟩
  · intro x
    apply m.le
    rw [← mulVec_mulVec]
    exact ⟨R *ᵥ x,rfl⟩
  · intro x l
    rw [← mulVec_mulVec,p x l]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc X R X,g,Matrix.mul_one]

omit [DecidableEq D] in
theorem Frame.idem : u.A*u.A=u.A := by
  apply Matrix.mulVec_injective
  funext x
  rw [← mulVec_mulVec,u.fixed _ (u.image _)]

omit [DecidableEq D] in
theorem Frame.onto (y : Fin n → ℂ) : ∃ x ∈ W, u.Hᵀ *ᵥ x=y := by
  refine ⟨u.H *ᵥ y,?_,by rw [mulVec_mulVec,u.orth,one_mulVec]⟩
  have l := u.image (u.H *ᵥ y)
  rwa [mulVec_mulVec,u.inside] at l

omit [DecidableEq D] in
theorem Frame.kernel (x : D → ℂ) (h : x ∈ W) : u.Hᵀ *ᵥ x=0 ↔ u.Aᵀ *ᵥ x=0 := by
  constructor
  · intro t
    have k := congrArg (fun M => M *ᵥ x) u.capture
    simp only [← mulVec_mulVec,u.fixed x h,t,mulVec_zero] at k
    exact k.symm
  intro t
  have l := congrArg Matrix.transpose u.inside
  rw [transpose_mul] at l
  rw [← l,← mulVec_mulVec,t,mulVec_zero]

theorem Frame.radical (x : D → ℂ) (h : x ∈ W) :
    u.Hᵀ *ᵥ x=0 ↔ ∀ y ∈ W, x ⬝ᵥ y=0 := by
  rw [u.kernel x h,mulVec_transpose]
  constructor
  · intro t y m
    rw [← u.fixed y m,dotProduct_mulVec,t,zero_dotProduct]
  intro z
  funext i
  have p := z _ (u.image (Pi.single i 1))
  rwa [dotProduct_mulVec,dotProduct_single_one] at p

end Holant.Framework.Reached
