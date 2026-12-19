import Holant.ChannelFlagScanClosed
import Holant.ChannelFlagScanChart

/-!
# Physical grids in their chosen coordinate bases
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Controlled.Axes Link
open scoped Classical Kronecker

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]
    (e : Word X ↪ D) (i : I) {G : View K D}

open Holant.Pauli Holant.Cook.Directed
variable [∀ i, Nonempty (X i)]

variable {J α : Type} [Fintype J] {E : J → Channel.Op D}
  {A : Replay.Audience α D} {R : Placement α D D} {L : Slot.Grid E}

omit [DecidableEq D] in
theorem individual (h : Conditional.Sectors E) (k : ∀ j, A.single R (E j))
    (g : ∀ i, A.double R (L.gate {i})) (j : J) (i : L.I) :
    A.double R (Slot.exchange (L.V j) {i}) := by
  have e : (E j ⊗ₖ E j) * L.gate {i} = Slot.exchange (L.V j) {i} := by
    rw [Slot.Grid.gate,Matrix.mul_sum,sum_eq_single_of_mem j (mem_univ _)]
    · exact (L.fixed j _).1
    intro l _ hn
    rw [← L.supp,← Slot.exchange_empty]
    exact L.apart h hn.symm _ _
  intro W hw
  rw [← e]
  exact W.mul (W.pair (k j W hw) (k j W hw)) (g i W hw)

variable [DecidableEq J]
    (u : (Σ j, Word (L.T j)) ≃ D)
    (mark : ∀ j i, L.T j i → D)

def gridFormat : Format D where
  Block := J
  Pos _ := L.I
  X := L.T
  cover := u
  mark := mark

theorem display_grid (h : Conditional.Sectors E) (k : ∀ j, A.single R (E j))
    (g : ∀ i, A.double R (L.gate {i})) (he : ∀ j, L.V j = inc ℂ (Controlled.Sum.slot u j)) :
    Display A R (gridFormat u mark) where
  projections := by
    intro j
    change J at j
    have hj := k j
    rw [← L.supp,he,inc_adjoint] at hj
    change A.single R (extend (Controlled.Sum.slot u j) 1)
    rw [extend,Matrix.mul_one]
    exact hj
  exchanges := by
    intro j
    change J at j
    intro i
    change L.I at i
    have hj := individual h k g j i
    rw [he,coordinate_exchange] at hj
    exact hj


end ReplayOp
end Holant.Channel.Filtration