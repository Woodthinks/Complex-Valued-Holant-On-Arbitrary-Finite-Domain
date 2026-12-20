import Holant.MachineScanFramedPage
import Holant.MachineTerminalHeadData

/-! Interpret the terminal register and slot projectors in the
same complex chart used by the numerical replay. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Slot.Grid
open Matrix Channel Conditional Hilbert
open Channel.Filtration Channel.Filtration.ReplayOp Oracle.Chart.Transfer
open scoped Classical Kronecker

variable {X J : Type} [Fintype X] [DecidableEq X] [Fintype J]
  {E : J → Channel.Op X} (G : Grid E) (u : View ℂ X) (hu : u.Isometry)

def inChart : Grid (fun j => Controlled.conj u.g (E j)) where
  I := G.I
  positions := G.positions
  test := G.test
  T := G.T
  dim := G.dim
  eq := G.eq
  live := G.live
  V j := u.g.val * G.V j
  iso j := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc u.g.valᴴ,hu.mul,
      Matrix.one_mul,G.iso]
  supp j := by
    rw [hu.change,expand,← G.supp,Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

theorem inChart_gate (s : Finset G.I) :
    (G.inChart u hu).gate s = Controlled.conj (u.pair u).g (G.gate s) := by
  rw [(hu.pair hu).change]
  simp only [Grid.gate,expand_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Slot.exchange (u.g.val * G.V j) s = expand (u.g.val ⊗ₖ u.g.val) (Slot.exchange (G.V j) s)
  rw [Slot.exchange,Slot.exchange,expand_comp,← Matrix.mul_kronecker_mul]

omit [DecidableEq X] in
private theorem turn_matrixSector (h : Sectors E) (i : G.I) (j : J) :
    turnExchange ((E j ⊗ₖ E j) * G.gate {i}) =
      (Fintype.card (rest (G.T j) i) : ℂ) • G.matrixSector i j := by
  rw [← G.position_range i j,G.on_label i h j]
  exact turn_space _

theorem inChart_matrixSector (h : Sectors E) (i : G.I) (j : J) :
    (G.inChart u hu).matrixSector i j =
      Controlled.conj (u.pair u.dual).g (G.matrixSector i j) := by
  let c := (Fintype.card (rest (G.T j) i) : ℂ)
  have h₁ := G.turn_matrixSector h i j
  have h₂ : turnExchange
      ((Controlled.conj u.g (E j) ⊗ₖ Controlled.conj u.g (E j)) *
        Controlled.conj (u.pair u).g (G.gate {i})) = c • (G.inChart u hu).matrixSector i j := by
    rw [← G.inChart_gate u hu]
    exact (G.inChart u hu).turn_matrixSector (hu.sectors h) i j
  rw [← u.product u,← Controlled.conj_mul] at h₂
  have turn : turnExchange (Controlled.conj (u.pair u).g ((E j ⊗ₖ E j) * G.gate {i})) =
      Controlled.conj (u.pair u.dual).g (turnExchange ((E j ⊗ₖ E j) * G.gate {i})) :=
    turnExchange_push u.g.val u.g.inv _
  rw [turn,h₁] at h₂
  have c0 : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact smul_right_injective _ c0 (by
    simpa only [Controlled.conj,Matrix.mul_smul,Matrix.smul_mul] using h₂.symm)

end Holant.Pauli.Slot.Grid

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Channel.Filtration Channel.Filtration.ReplayOp Descent
open scoped Classical Kronecker

variable {D K Ω : Type} [Fintype D] [DecidableEq D] [Field K] [Field Ω]
  {π : Place Ω} {ρ : K →+* Ω} {a : ChartFrame D D Ω}

def ChartFrame.HoldsMatrixSector (π : Place Ω) (ρ : K →+* Ω) (a : ChartFrame D D Ω)
    (Q : Channel.Op (D × D)) (R : Matrix (D × D) (D × D) K) : Prop :=
  (a.numeric.pair a.numeric.dual).Holds π ρ (Controlled.conj (a.source.pair a.source.dual).g Q) R

theorem ChartFrame.HoldsMatrixSector.transpose
    {Q : Channel.Op (D × D)} {R : Matrix (D × D) (D × D) K}
    (h : a.HoldsMatrixSector π ρ Q R) : a.dual.HoldsMatrixSector π ρ Qᵀ Rᵀ := by
  unfold HoldsMatrixSector at *
  change (a.numeric.dual.pair a.numeric).Holds π ρ
    (Controlled.conj (a.source.dual.pair a.source).g Qᵀ) Rᵀ
  have eq : (a.numeric.pair a.numeric.dual).dual = a.numeric.dual.pair a.numeric := by
    cases a.numeric
    rfl
  have es : (a.source.pair a.source.dual).dual = a.source.dual.pair a.source := by
    rw [View.dual_pair,View.twice]
  rw [← eq,← es,View.adjoint]
  exact h.transpose

end Holant.Oracle.Chart.Transfer
