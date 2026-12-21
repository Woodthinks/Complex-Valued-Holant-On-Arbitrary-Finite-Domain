import Framework.PairTensor
import Framework.ReachStages

/-! In an invariant space every nonzero binary factor has nonnegative charge. At charge zero its two core membership bits agree. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Structure Sliding Incidence
variable {D : Type} [Fintype D] [DecidableEq D]
variable {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)
variable {I : Type} {r : I → ℕ} (f : (i : I) → Tensor D (r i)) (u₀ : Invariant f W)

omit [DecidableEq D] in
include u₀ in
theorem keeps (B : Matrix D D ℂ) (b : Letter f B) : Keeps u.A B := by
  apply Matrix.mulVec_injective
  funext x
  simp only [← Matrix.mulVec_mulVec]
  exact u.fixed _ (u₀ _ b _ (u.image x))

theorem zero_pair (t : Fin 2 → Tag)
    (h : (t 0=.radial → t 1=.free) ∧ (t 0=.main → t 1≠.dark))
    (k : (t 1=.radial → t 0=.free) ∧ (t 1=.main → t 0≠.dark)) : Viable t := by
  obtain ⟨a,b⟩ := valid_pair _ _ h k
  rw [Viable,Fin.sum_univ_two]
  refine ⟨a,?_⟩
  intro z e
  have l : t 0=.main ∨ t 1=.main := by
    rcases e with e|⟨i,e⟩
    · omega
    fin_cases i
    · exact .inl e
    · exact .inr e
  intro i
  fin_cases i
  · exact (b z l).1
  · exact (b z l).2

theorem pair_charge {k : ℕ} (g : Tensor D k) (e : k=2)
    (t : Fin k → Tag) (U : Fin k → Matrix D D ℂ) (a : ∀ i, Fits u.A (t i) (U i))
    (m : Keeps u.A (matrix g e)) (l : Keeps u.A (matrix g e)ᵀ)
    (z : localize g U≠0) : Viable t := by
  subst k
  have h := nonzero z
  rw [transformed] at h
  have r := pair m l (a 0) (a 1) h
  have p : Keeps u.A (matrix g rfl)ᵀᵀ := by rw [transpose_transpose];exact m
  exact zero_pair t r (pair l p (a 1) (a 0) (mirror h))

end Holant.Framework.Reached
