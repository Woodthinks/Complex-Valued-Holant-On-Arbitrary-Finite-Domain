import Holant.ResidueRegisteredPureTransfer
import Holant.ClassicalUniformPrefixValue

/-! A pure local pair preserves the scalar center and transports the
complete center, including all spectator normalizations. -/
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

omit [DecidableEq X] [Nonempty B] in
theorem through_packet (hv : Vᴴ * V = 1) (m : Proportional M) (T : Projective J I) :
    let F := bridge U V M
    ∃ R : Projective A I,
      expand (C F Fᴴ) (∑ i,outer (packetLine V T i))ᵀ =
        ∑ i,outer (packetLine U R i) := by
  obtain ⟨R,e⟩ := bridge_packet_transfer (U := U) hv m T
  refine ⟨R,?_⟩
  rw [Matrix.transpose_sum,expand_sum,← Equiv.sum_comp (Equiv.neg I) (fun t => outer (packetLine U R t))]
  apply Finset.sum_congr rfl
  intro i _
  rw [conjugate_outer _ _ ((packetLine_sectors V T hv).adj i),e]
  rfl

omit [DecidableEq X] in
theorem through_scalar (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (m : Proportional M) :
    let F := bridge U V M
    expand (C F Fᴴ) (scalarSlotCenter V)ᵀ = scalarSlotCenter U := by
  let F := bridge U V M
  have rel := bridge_pure hu hv m
  have card : (Fintype.card (J × J) : ℂ) = (Fintype.card (A × A) : ℂ) := by
    rw [← space_trace _ hv,← space_trace _ hu]
    calc
      _ = Matrix.trace (space V)ᵀ := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Fᴴ * F) := congrArg Matrix.trace rel.left.symm
      _ = Matrix.trace (F * Fᴴ) := Matrix.trace_mul_comm _ _
      _ = _ := congrArg Matrix.trace rel.right
  have e : expand F (space V)ᵀ = space U := by
    rw [expand,Matrix.mul_assoc,rel.onQ,rel.right]
  dsimp only
  rw [scalarSlotCenter,Matrix.transpose_smul,expand_scalar,
    conjugate_outer _ _ (space_positive V).isHermitian.eq,e,card,scalarSlotCenter]

omit [DecidableEq X] in
theorem through_pure (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (m : Proportional M)
    {b : Prop} {Z₀ : Op ((X × X) × (X × X))} (s : PrefixValue V b Z₀) :
    let F := bridge U V M
    PrefixValue U b (expand (C F Fᴴ) Z₀ᵀ) := by
  by_cases full : b
  · obtain ⟨n,g,T,eq⟩ := s.1 full
    let _ := g
    obtain ⟨R,out⟩ := through_packet (U := U) hv m T
    rw [eq]
    exact prefix_packet full R out
  rw [s.2 full]
  exact prefix_scalar full (through_scalar hu hv m)

end Holant.Pauli.Slot.Hilbert
