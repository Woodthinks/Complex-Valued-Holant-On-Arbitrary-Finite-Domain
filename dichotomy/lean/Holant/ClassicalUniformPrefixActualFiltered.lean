import Holant.ClassicalUniformPrefixScaled
import Holant.ClassicalUniformPrefixJoint
import Holant.ClassicalUniformPrefixConditionedChange
import Holant.ClassicalUniformPrefixPresentedSupport
import Holant.ClassicalUniformPrefixRegisterGate

/-! At each live branch, the common fixed-prefix filtered gate is
exactly the intrinsic register embedded into the physical charts. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History Slot.Hilbert Mixing
open scoped Classical Kronecker MatrixOrder ComplexOrder

private theorem prefix_filtered_congr {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {A B : Op (X × Y)} (eq : A = B) (ha : A.PosSemidef) (hb : B.PosSemidef) :
    powerAt (History.positivity A (powerAt (left_pos ha) (-(1/2)))) 0 =
      powerAt (History.positivity B (powerAt (left_pos hb) (-(1/2)))) 0 := by
  subst B
  rfl

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

set_option maxHeartbeats 560000 in
theorem prefixFiltered_actual_branch (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready window.s)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j window.s) :
    let h := (selection.history H v initial).join packets
    let grid := Slot.Array.grid (selection.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
      (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
    let U := selection.localChart v a
    let Uj := Slot.chart U j
    let Vprefix := Slot.Spread.rightView U window.s
    let Vcompressed := Vprefix * (K.inclusion ⊗ₖ (1 : Op (Slice (selection.Row v a) window.sᶜ)))
    prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) (a,b) =
      expand (lift Uj ⊗ₖ lift Vcompressed) (window.middleRegister K) := by
  let h := (selection.history H v initial).join packets
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
    (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  let U := selection.localChart v a
  let Uj := Slot.chart U j
  let Ui := Slot.chart U window.i
  let Vprefix := Slot.Spread.rightView U window.s
  let Vcompressed := Vprefix * (K.inclusion ⊗ₖ (1 : Op (Slice (selection.Row v a) window.sᶜ)))
  obtain ⟨c,hc,rawEq⟩ := selection.conditioned_scaled_branch v f a ready window
  have rawPositive := (present_pos
    (joint Uj Vprefix) Ui (Change.reduced_psd (κ • selection.ketAt f v a) window.three)).smul
      (by exact_mod_cast hc.le : (0 : ℂ) ≤ c)
  have chartIso : Uᴴ * U = 1 := grid.iso a
  have ujIso : Ujᴴ * Uj = 1 := Slot.chart_iso chartIso j
  have uiIso : Uiᴴ * Ui = 1 := Slot.chart_iso chartIso window.i
  have prefixIso : Vprefixᴴ * Vprefix = 1 := Slot.Spread.right_iso chartIso window.s
  have compressedIso : Vcompressedᴴ * Vcompressed = 1 := by
    unfold Vcompressed
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vprefixᴴ Vprefix,prefixIso,Matrix.mul_one,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,K.isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have source : History.positivePart h raw (a,b) =
      (c : ℂ) • present (joint Uj Vcompressed) Ui (window.middleDensity K) := by
    have fixed := History.positivePart_fixed h raw (a,b) (by
      unfold raw
      dsimp only
      erw [rawEq]
      exact rawPositive)
    rw [fixed]
    unfold raw
    dsimp only
    erw [rawEq]
    rw [← window.middle_compressed K]
    exact congrArg ((c : ℂ) • ·) (present_joint_expand_right Uj Vprefix Ui K.inclusion (window.middleDensity K))
  have marginal : (left (window.middleDensity K)).PosDef := by
    rw [window.middle_left_independent K nontrivial independent]
    exact K.joint_density_positive
  have embedded := History.scaled_joint_filtered_support Ui ujIso compressedIso uiIso
    (window.middleDensity_positive K) marginal hc
  have reindexed := window.middle_support_reorder K
  rw [← window.middle_left_independent K nontrivial independent] at reindexed
  change (powerAt (History.positivity (History.positivePart h raw (a,b))
    (powerAt (left_pos (History.positivePart_positive h raw (a,b))) (-(1/2)))) 0).submatrix
      (weave _ _ _ _) (weave _ _ _ _) = _
  refine Eq.trans ?_ (embedded.trans ?_)
  · exact congrArg (fun R => Matrix.submatrix R (weave _ _ _ _) (weave _ _ _ _))
      (prefix_filtered_congr source (History.positivePart_positive h raw (a,b))
        ((present_pos (joint Uj Vcompressed) Ui (window.middleDensity_positive K)).smul
          (by exact_mod_cast hc.le)))
  · exact congrArg (Channel.expand (lift Uj ⊗ₖ lift Vcompressed)) reindexed

end Holant.Pauli.Sites.Selection
