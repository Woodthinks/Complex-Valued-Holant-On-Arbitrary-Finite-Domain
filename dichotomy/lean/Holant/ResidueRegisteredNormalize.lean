import Holant.ResidueRegisteredReset
import Holant.ResidueRegisteredPureCenter
import Holant.ClassicalUniformPrefixDead
import Holant.ClassicalSectorPowerScaling

/-! Support projection removes the scalar of a product transition
and preserves the entire center of a pure transition. -/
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


variable {b : Prop} {P R : Op ((X × X) × (X × X))}

omit [DecidableEq X] in
theorem PrefixValue.projector (s : PrefixValue U b P) (hu : Uᴴ * U = 1) :
    P * P = P := by
  by_cases yes : b
  · obtain ⟨n,g,T,eq⟩ := s.1 yes
    let _ := g
    rw [eq]
    exact (packetLine_sectors U T hu).outer_span_idempotent (packetLine_trace U T hu)
  rw [s.2 yes]
  exact scalarSlotCenter_idempotent _ hu

theorem PrefixValue.normalized (s : PrefixValue U b P) (hu : Uᴴ * U = 1)
    (positive : R.PosSemidef) {c : ℂ} (live : c ≠ 0) (eq : R = c • P) :
    PrefixValue U b (powerAt positive 0) := by
  have pr : SupportOf P P :=
    ⟨(s.positive hu).isHermitian.eq,s.projector hu,fun _ h => h⟩
  have hr : SupportOf R P := eq.symm ▸ Center.scale_support pr live
  rw [← hr.eq_powerAt positive]
  exact s

theorem through_product (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    {Z₀ : Op ((X × X) × (X × X))} (s : PrefixValue V b Z₀)
    (positive : (expand (Z (space U) (space V)ᵀ) Z₀ᵀ).PosSemidef) :
    PrefixValue U False (powerAt positive 0) := by
  obtain ⟨c,hc,eq⟩ := reset_expansion (space U) (space V) (space_positive V).isHermitian.eq
    (projection hv) (spatial hv).ne' Z₀ (s.fixes_space hv)
  let n := (Fintype.card (A × A) : ℂ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have yes : PrefixValue U False (scalarSlotCenter U) := prefix_scalar id rfl
  refine yes.normalized hu positive (mul_ne_zero hc hn) ?_
  rw [eq,scalarSlotCenter,smul_smul,mul_assoc,mul_inv_cancel₀ hn,mul_one]

end Holant.Pauli.Slot.Hilbert
