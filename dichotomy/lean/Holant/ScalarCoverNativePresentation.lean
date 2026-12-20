import Holant.ScalarCoverNativeUnits
import Holant.ScalarCoverIntegralNormalize
import Holant.ChannelFlagRegisteredCoverFit

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Tour PhaseFlow.Palette Holant.Pauli.Torus
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}

section Integral
variable {R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
  {Ω : Type} (x : Ω → ∀ v, Occupied n.scan.Selection
    (n.scan.r.updated n.scan.adjusted book.original) v)

/-- The exclusions already imposed by normalization suffice for all
integral rows, including the determinant-one condition after reduction. -/
theorem integralPresentation_exists :
    ∃ (T : ∀ u, CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
      (rows : IntegralRows n.place book.table x T),
      PureNormalization x T n.place book.table rows ∧
      ReducedRows x T n.place book.table rows := by
  obtain ⟨T⟩ := coverBlocks_exists (A:=n.scan.diagonal) x book.table n.restart.valid
    (n.scan.flat book.original).available (n.scan.phased_complete book.original)
    (n.scan.normalized n.placement.reads book.original)
  have hL : n.place.Avoids (protect (bookEntries D b M J)) :=
    fun z hz => n.conditions.extraUnits z (.inr (.inl (.inl (.inl (.inl hz)))))
  have hM : n.place.Avoids (protect (detNormalized (bookEntries D b M J) (Fintype.card D))) :=
    fun z hz => n.conditions.extraUnits z (.inr (.inl (.inl (.inl (.inr hz)))))
  exact ⟨T,normalizedIntegralRows x T n.place book.table hL hM,
    normalizedIntegralRows_pure x T n.place book.table hL hM,
    normalizedIntegralRows_reduce_det x T n.place book.table hL hM⟩
end Integral

variable {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "B" => n.placement.viewed
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "W" => n.scan.Selection

theorem dead_sector_value (q : ∀ e, (W).J (headAt (Many.ends G) e)) (v : Fin G.vertices)
    (dead : (W).ketAt f v ((B).sectorLabels q v) = 0) :
    labelledSum (Many.ends G) ((W).J ∘ headAt (Many.ends G)) n.placement.plan.mask q y = 0 := by
  let pin := Many.ends G
  let a := (B).sectorLabels q v
  obtain ⟨c,scale⟩ := n.output_native_units
  unfold labelledSum
  refine Finset.sum_eq_zero fun z _ => ?_
  split
  next valid =>
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    have allowed (i : ports G v) : n.placement.plan.mask (pin ⟨v,i⟩).1
        (((B).rename ⟨v,i⟩).block (a i)) (layout pin (z,z) v i) := by
      rw [show ((B).rename ⟨v,i⟩).block (a i) = q (pin ⟨v,i⟩).1 from (B).sectorLabels_read q v i]
      have coord : layout pin (z,z) v i = z (pin ⟨v,i⟩).1 := by
        change (if (pin ⟨v,i⟩).2 then z (pin ⟨v,i⟩).1 else z (pin ⟨v,i⟩).1) = _
        simp only [ite_self]
      rw [coord]
      exact valid _
    let row := ((B).wordMaskEquiv v a).symm (fun i => ⟨layout pin (z,z) v i,allowed i⟩)
    have word : (B).word v a row = layout pin (z,z) v := by
      funext i
      exact congrArg Subtype.val (congrFun (((B).wordMaskEquiv v a).apply_symm_apply
        (fun j => ⟨layout pin (z,z) v j,allowed j⟩)) i)
    rw [← word,scale,book.reduced_actualPrimal_zero_of_ket_zero v a dead row,mul_zero]
  next => rfl

/-- Every nonzero sector has a compatible book occupation. -/
theorem sector_occupation (edge : Fin G.edges → Equiv.Perm Unit)
    (q : ∀ e, (W).J (headAt (Many.ends G) e))
    (live : labelledSum (Many.ends G) ((W).J ∘ headAt (Many.ends G)) n.placement.plan.mask q y ≠ 0) :
    ∃ a : Unit → ∀ v, Occupied W f v,
      (∀ u e, ((B).branchNetwork f).label e true
        (a (edge e u) (((B).branchNetwork f).site e true)) =
          ((B).branchNetwork f).label e false (a u (((B).branchNetwork f).site e false))) ∧
        (fun e => (B).coverSector a ((),e)) = q :=
  (B).compatible_sector_of_live edge q fun v zero => live (book.dead_sector_value q v zero)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
