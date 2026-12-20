import Holant.ClassicalUniformPrefixActualFiltered
import Holant.ClassicalUniformPrefixBlockRestriction

/-! The common physical matched model restricts branchwise to the
actual intrinsic first-change register, block by block. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

theorem prefix_model_actual_blocks (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j) (K : Change.PrefixSupport ready window.s)
    (nontrivial : 1 < ready.ranks.dim j)
    (independent : ready.ranks.independent j window.s)
    (model : ((selection.history H v initial).join packets).J →
      Option (Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))))
    (rho : let h := (selection.history H v initial).join packets
      let grid := Slot.Array.grid (selection.grids v)
      let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
        (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
      ∀ z,branchRho (model z) =
        (trace (prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z) :
    let h := (selection.history H v initial).join packets
    let grid := Slot.Array.grid (selection.grids v)
    let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
      (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
    let U := selection.localChart v a
    let Uj := Slot.chart U j
    ∃ (M : Blocks (selection.Row v a j × selection.Row v a j) (Fin K.dim × Fin K.dim))
      (e : Fin M.n ≃ Fin (branchCount (model (a,b)))),
      M.rho = (trace (prefixFiltered h (History.positivePart h raw)
        (History.positivePart_positive h raw) (a,b)))⁻¹ • window.middleRegister K ∧
      ∀ i,expand (lift Uj) (MatchedSpace.block M i) = branchLine (model (a,b)) (e i) := by
  let h := (selection.history H v initial).join packets
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
    (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  let U := selection.localChart v a
  let Uj := Slot.chart U j
  let Vprefix := Slot.Spread.rightView U window.s
  let Vcompressed := Vprefix * (K.inclusion ⊗ₖ (1 : Op (Slice (selection.Row v a) window.sᶜ)))
  let W := prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) (a,b)
  have chartIso : Uᴴ * U = 1 := grid.iso a
  have ujIso : Ujᴴ * Uj = 1 := Slot.chart_iso chartIso j
  have prefixIso : Vprefixᴴ * Vprefix = 1 := Slot.Spread.right_iso chartIso window.s
  have compressedIso : Vcompressedᴴ * Vcompressed = 1 := by
    unfold Vcompressed
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vprefixᴴ Vprefix,prefixIso,Matrix.mul_one,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,K.isometry,
      Matrix.conjTranspose_one,Matrix.one_mul,Matrix.one_kronecker_one]
  have liftU := Slot.Hilbert.iso ujIso
  have liftV := Slot.Hilbert.iso compressedIso
  have embedding : W = expand (lift Uj ⊗ₖ lift Vcompressed) (window.middleRegister K) :=
    selection.prefixFiltered_actual_branch H v initial packets f a b ready window K nontrivial independent
  have pairIso : (lift Uj ⊗ₖ lift Vcompressed)ᴴ * (lift Uj ⊗ₖ lift Vcompressed) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,liftU,liftV,Matrix.one_kronecker_one]
  have live : W ≠ 0 := by
    intro zero
    have pulled := congrArg (expand (lift Uj ⊗ₖ lift Vcompressed)ᴴ) zero
    have impossible : window.middleRegister K = 0 := by
      rw [embedding,expand_pull pairIso] at pulled
      simpa [Channel.expand] using pulled
    exact window.middleRegister_live K nontrivial independent impossible
  obtain ⟨M,e,eq,blocks⟩ := History.branch_restricted_blocks (lift Uj) (lift Vcompressed)
    (model (a,b)) W (window.middleRegister K) liftU liftV
    (History.prefixFiltered_positive h _ _ (a,b)) live (rho (a,b)) (c := 1) (by simpa using embedding)
  exact ⟨M,e,by simpa using eq,blocks⟩

end Holant.Pauli.Sites.Selection
