import Holant.ResiduePhasePlacedSlot
import Holant.MachineRegisteredSupportRead
import Holant.ClassicalRoutePeerUnit
import Holant.ClassicalRouteChartFrame
/-! Passing to the other end of an edge transposes the two slot
embeddings, interchanges the gauges and reciprocates the scalar. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Chart.Transfer Pauli.Route
open scoped Classical

variable {X A B Y Z K : Type} [Fintype X] [DecidableEq X] [Fintype A] [Fintype B]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [Field K] {P Q : Matrix X X K}
  (s : SlotLift P A) (t : SlotLift Q B) (e : Y ≃ X) (a : Z ≃ A) (b : Z ≃ B)
  (g h : Coordinates X K)

variable {Pc : Matrix X X ℂ} (c : SlotLift Pc A) (u : Coordinates X ℂ) {ν : Descent.Place K}

def ReadsFrame (ν : Descent.Place K) (c : SlotLift Pc A) (s : SlotLift P A)
    (u : Coordinates X ℂ) (g : Coordinates X K) (F F' : Matrix A A ℂ) : Prop :=
  Along ν ((u.U * c.U) * between F' F) (g.U * s.U) ∧
  Along ν (between F F' * (c.V * u.V)) (s.V * g.V)

variable {c s g u} {F F' : Matrix A A ℂ}

theorem ReadsFrame.transpose (h : ReadsFrame ν c s u g F F') :
    ReadsFrame ν c.transpose s.transpose u.dual g.dual F'ᵀ Fᵀ := by
  have b : (between F F')ᵀ = between Fᵀ F'ᵀ := rfl
  have b' : (between F' F)ᵀ = between F'ᵀ Fᵀ := rfl
  have x := h.2.transpose
  have y := h.1.transpose
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_mul,b] at x
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_mul,b'] at y
  exact ⟨x,y⟩

theorem ReadsFrame.placed (h : ReadsFrame ν c s u g F F') (left : F' * F = 1) (right : F * F' = 1) :
    Along ν (c.placedSlot e a u F F' left right).U (s.numberedSlot e a g).U ∧
      Along ν (c.placedSlot e a u F F' left right).V (s.numberedSlot e a g).V :=
  s.placedSlot_along e a g c u _ _ left right h.1 h.2

theorem ReadsFrame.rescaled {d : SlotLift P A} (r : ℂ) (hr : r ≠ 0) (r' : K)
    (read : Scalar ν r r') (live : r' ≠ 0)
    (raw : ReadsFrame ν c d u g F F')
    (first : g.U * s.U = r' • (g.U * d.U)) (last : s.V * g.V = r'⁻¹ • (d.V * g.V)) :
    ReadsFrame ν (c.rescale r hr) s u g F F' := by
  unfold ReadsFrame
  rw [first,last]
  change Along ν ((u.U * (r • c.U)) * between F' F) _ ∧
    Along ν (between F F' * ((r⁻¹ • c.V) * u.V)) _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  exact ⟨raw.1.smul read,raw.2.smul (read.inv live)⟩

omit [DecidableEq X] in
theorem turn_slot (side : Bool) :
    (s.oriented (!side)).U = (s.oriented side).Vᵀ ∧
      (s.oriented (!side)).V = (s.oriented side).Uᵀ := by
  cases side <;> exact ⟨rfl,rfl⟩

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Pauli.Route
open Matrix
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

theorem Coordinates.dual_matrix (u : Coordinates D K) :
    u.dual.matrixLift = u.matrixLift.dual := by
  rfl

end Holant.Pauli.Route

namespace Holant.Oracle.Chart.Transfer
open Channel.Filtration Channel.Filtration.ReplayOp Pauli.Route Matrix
open scoped Classical

variable {D K : Type} [Fintype D] [DecidableEq D] [Field K]

theorem ChartFrame.dual_spin (a : ChartFrame D D K) :
    a.dual.routeSpin = a.routeSpin.dual := by
  rfl

end Holant.Oracle.Chart.Transfer
