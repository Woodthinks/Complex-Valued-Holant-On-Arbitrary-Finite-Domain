import Holant.ClassicalLiftNormalize
import Holant.ClassicalPeriodEndpoints

/-!
# The matrix-space sectors of a formal position

All positions use the same physical pair of opposite wires. Distinct
classical labels have orthogonal images in that ambient matrix space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]
  {U : Matrix X (A × B) ℂ}

theorem local_support (hu : Uᴴ * U = 1) :
    Channel.paired (U * Uᴴ) (U * Uᴴ) * lift U = lift U := by
  have he := intertwine hu (1 : Op A)
  rw [action_one,show Channel.paired (1 : Op A) 1 = 1 by
    rw [Channel.paired,Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one],
    Matrix.mul_one] at he
  rw [lift,Matrix.mul_smul,he]

theorem projection [Nonempty B] (hu : Uᴴ * U = 1) :
    space U * space U = space U := by
  rw [space,Matrix.mul_assoc,← Matrix.mul_assoc (lift U)ᴴ,iso hu,Matrix.one_mul]

theorem spatial [Nonempty B] [Nonempty A] (hu : Uᴴ * U = 1) :
    0 < trace (space U) := by
  rw [space,Matrix.trace_mul_comm,iso hu,Matrix.trace_one]
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem space_positive (U : Matrix X (A × B) ℂ) : (space U).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem legal [Nonempty B] [Nonempty A] (hu : Uᴴ * U = 1) : Transition.Support (space U) :=
  ⟨projection hu,(spatial hu).ne'⟩

end Slot.Hilbert

namespace Slot.Grid

open Hilbert Conditional

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}
  (L : Grid E) (i : L.I)

abbrev matrixSector (j : J) := space (L.position i j)

omit [Fintype J] in
theorem position_iso (j : J) : (L.position i j)ᴴ * L.position i j = 1 :=
  chart_iso (L.iso j) i

omit [Fintype J] in
theorem position_range (j : J) : L.position i j * (L.position i j)ᴴ = E j :=
  (chart_support _ _).trans (L.supp j)

omit [Fintype J] in
theorem in_place (j : J) :
    Channel.paired (E j) (E j) * L.matrixSector i j = L.matrixSector i j := by
  rw [← L.position_range i j,matrixSector,space,← Matrix.mul_assoc,local_support (L.position_iso i j)]

omit [Fintype J] in
theorem matrix_sectors (h : Sectors E) : Sectors (L.matrixSector i) where
  adj j := (space_positive _).isHermitian.eq
  idem j := projection (L.position_iso i j)
  live j := fun he => (spatial (L.position_iso i j)).ne' (by change trace (L.matrixSector i j) = _; rw [he,Matrix.trace_zero])
  orth j k hjk := by
    have e : L.matrixSector i j * Channel.paired (E j) (E j) = L.matrixSector i j := by
      have e := congrArg Matrix.conjTranspose (L.in_place i j)
      rw [Matrix.conjTranspose_mul,paired_star,h.adj,
        show (L.matrixSector i j)ᴴ = L.matrixSector i j from
          (space_positive (L.position i j)).isHermitian.eq] at e
      exact e
    rw [← e,← L.in_place i k,Matrix.mul_assoc,← Matrix.mul_assoc (Channel.paired _ _),paired_mul,
      h.orth _ _ hjk]
    simp [Channel.paired]

theorem on_label (h : Sectors E) (j : J) :
    ((L.position i j * (L.position i j)ᴴ) ⊗ₖ (L.position i j * (L.position i j)ᴴ)) *
      L.gate {i} = localSwap (L.position i j) := by
  rw [L.position_range,gate,Matrix.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    (L.fixed j _).1,exchange_chart]
  · rfl
  intro k _ hkj
  rw [← (L.fixed k _).1,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,h.orth _ _ hkj.symm,
    Matrix.zero_kronecker,Matrix.zero_mul]

end Slot.Grid

end Holant.Pauli

