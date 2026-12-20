import Holant.ClassicalUniformPrefixConditioned
import Holant.ClassicalUniformPrefixPresent
import Holant.ClassicalUniformPrefixChangeCenter

/-! The common conditioned triple gate gives the actual complete
center at the first change of any fixed prefix order. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (a : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

theorem conditioned_prefix_change_center (available : Available (N.P v) S (f v))
    {j : selection.Positions v} (ready : Ready (selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready window.s)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j window.s)
    (pair : ready.ranks.independent j {window.i})
    (dependent : ready.ranks.dependent j (insert window.i window.s)) :
    let h := (selection.history H v a).join packets
    let P := arena (N.P v)
    let U := Slot.chart (selection.localChart v a) j
    ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective (Slot.Array.Row (selection.grids v) a j) (Fin n)),
      n = Fintype.card (Slot.Array.Row (selection.grids v) a j) ^ 2 ∧
      h.Has (Physical.matrices (Physical.matrices P)) (∑ i,outer (packetLine U T i)) := by
  let h := (selection.history H v a).join packets
  let P := arena (N.P v)
  let U := selection.localChart v a
  let Uj := Slot.chart U j
  let Ui := Slot.chart U window.i
  let Vprefix := Slot.Spread.rightView U window.s
  let Vcompressed := Vprefix * (K.inclusion ⊗ₖ (1 : Op (Slice (Slot.Array.Row (selection.grids v) a) window.sᶜ)))
  have chartIso : Uᴴ * U = 1 := (Slot.Array.grid (selection.grids v)).iso a
  have ujIso : Ujᴴ * Uj = 1 := Slot.chart_iso chartIso j
  have uiIso : Uiᴴ * Ui = 1 := Slot.chart_iso chartIso window.i
  have prefixIso : Vprefixᴴ * Vprefix = 1 := Slot.Spread.right_iso chartIso window.s
  have compressedIso : Vcompressedᴴ * Vcompressed = 1 := by
    unfold Vcompressed
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vprefixᴴ Vprefix,prefixIso,Matrix.mul_one,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,K.isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have gate := selection.conditioned_prefix_has H v a packets f available ready window
  rw [← window.middle_compressed K] at gate
  have packed := Slot.Hilbert.present_joint_expand_right Uj Vprefix Ui K.inclusion (window.middleDensity K)
  have lifted := (congrArg (h.Has ((P.pair P).pair P)) packed).mp gate
  exact window.middle_change_center K H h P P P Uj Vcompressed Ui ujIso compressedIso uiIso
    nontrivial independent pair dependent lifted

end Holant.Pauli.Sites.Selection
