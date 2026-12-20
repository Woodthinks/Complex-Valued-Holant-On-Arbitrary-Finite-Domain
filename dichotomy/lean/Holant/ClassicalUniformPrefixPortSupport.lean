import Holant.ClassicalUniformPrefixPortRead
import Holant.ClassicalUniformPrefixDead

/-! A support power strips the port spectator weight simultaneously
for the scalar and the packet outputs. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z A B C : Type}
  [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C] [Nonempty C]
  (e : X × Y ≃ Z) (U : Matrix Z (A × B) ℂ) (V : Matrix X (A × C) ℂ) (R : Op Y)


theorem support_scaled_projection {M P : Op X} {c : ℂ}
    (positive : M.PosSemidef) (target : P.PosSemidef) (idem : P*P = P)
    (live : c ≠ 0) (scale : M = c • P) : powerAt positive 0 = P := by
  have support : SupportOf M P := by
    refine ⟨target.isHermitian.eq,?_,fun A h => ?_⟩
    · rw [scale,Matrix.mul_smul,idem]
    rw [scale,Matrix.smul_mul] at h
    exact (smul_eq_zero.mp h).resolve_left live
  exact (support.eq_powerAt positive).symm

def portSupport {M : Op ((Z × Z) × (Z × Z))} (positive : M.PosSemidef) :=
  powerAt (portRead_positive e positive) 0

omit [Fintype Z] [DecidableEq Y] [DecidableEq Z] in
theorem portSupport_dead {M : Op ((Z × Z) × (Z × Z))} (positive : M.PosSemidef)
    (dead : M = 0) : portSupport e positive = 0 :=
  History.support_zero _ (by rw [dead,portRead_zero])

omit [DecidableEq Y] [DecidableEq Z] in
theorem portSupport_value
    (action : ∀ A₀, (Slot.action U A₀).submatrix e e = Slot.action V A₀ ⊗ₖ R)
    (iso : Uᴴ * U = 1) (localIso : Vᴴ * V = 1)
    {M : Op ((Z × Z) × (Z × Z))} (positive : M.PosSemidef)
    {p : Prop} (value : PrefixValue U p M) :
    PrefixValue V p (portSupport e positive) := by
  have live := outer_trace_ne (port_spectator_live e U V R action iso)
  by_cases active : p
  · obtain ⟨n,group,T,eq⟩ := value.1 active
    let _ : AddCommGroup (Fin n) := group
    have lines := packetLine_sectors V T localIso
    have tr := packetLine_trace V T localIso
    apply prefix_packet active T
    exact support_scaled_projection _ (lines.outer_span_positive tr) (lines.outer_span_idempotent tr)
      live (by rw [eq,portRead_packet e U V R action T])
  apply prefix_scalar active
  exact support_scaled_projection _ (scalarSlotCenter_positive V) (scalarSlotCenter_idempotent V localIso)
    live (by rw [value.2 active,portRead_scalar e U V R action])

end Holant.Pauli.Slot.Hilbert
