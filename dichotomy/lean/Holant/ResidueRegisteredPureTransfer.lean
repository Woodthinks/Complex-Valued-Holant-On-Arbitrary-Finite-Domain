import Holant.ResidueRegisteredLineBridge
import Holant.ResidueRegisteredObservation

/-! Propagation through a pure pair on the two embedded matrix factors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Toral Holant.ClassicalSum.Cycle.Transition
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X A B J K I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype I] [AddCommGroup I]
  {U : Matrix X (A × B) ℂ} {V : Matrix X (J × K) ℂ} {M : Matrix A J ℂ}

theorem pull_isometry {L R T : Type} [Fintype L] [Fintype R] [DecidableEq R]
    (F : Matrix T R ℂ) {W : Matrix L R ℂ} (hw : Wᴴ * W = 1) (P : Op R) :
    expand (F * Wᵀ) (expand W P)ᵀ = expand F Pᵀ := by
  have h : Wᵀ * (Wᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
      hw,Matrix.transpose_one]
  simp only [expand,Matrix.transpose_mul,Matrix.conjTranspose_mul,
    ← Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc F Wᵀ,h,Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_assoc (F * Pᵀ) Wᵀ,h,Matrix.mul_one]

theorem conjugate_outer {L : Type} [Fintype L] (F P : Op L) (adj : Pᴴ = P) :
    expand (C F Fᴴ) (outer P)ᵀ = outer (expand F Pᵀ) := by
  have he : C F Fᴴ = paired F F := by
    ext i j
    rfl
  have tr : (outer P)ᵀ = outer Pᵀ := by
    have h : (outer P)ᵀ = outer (Pᴴ)ᵀ := by
      ext ⟨x,y⟩ ⟨u,v⟩
      change P u v * star (P x y) = star (P x y) * star (star (P u v))
      rw [star_star,mul_comm]
    rwa [adj] at h
  rw [he,tr,Projective.outer_expansion]
  rfl

omit [DecidableEq X] [Nonempty B] in
theorem bridge_packet_transfer (hv : Vᴴ * V = 1) (m : Proportional M) (T : Projective J I) :
    ∃ R : Projective A I,∀ i,
      expand (bridge U V M) (packetLine V T i)ᵀ = packetLine U R (-i) := by
  obtain ⟨R,eq⟩ := T.normalized_line_transfer m
  refine ⟨R,fun i => ?_⟩
  rw [bridge,packetLine,packetLine,pull_isometry _ (iso hv),← eq]
  simp [expand,Matrix.mul_assoc]

end Holant.Pauli.Slot.Hilbert
