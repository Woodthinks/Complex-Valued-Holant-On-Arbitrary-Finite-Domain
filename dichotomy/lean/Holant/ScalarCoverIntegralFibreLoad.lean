import Holant.ScalarCoverFibre
import Holant.ScalarCoverIntegralFibreData
import Holant.ScalarCoverRegisteredNumbering
import Holant.MachineRegisteredFibreSupport

/-! A valid anchor contributes one nonzero factor per vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Quadratic.Mixed.WeylNetwork
open scoped Classical

section Solver
open Quadratic.Mixed Oracle.Chart.Weyl
attribute [local instance] portFinite portDecidable

theorem typed_load_support {L : Type} [Field L] (Z : TypedFibre L)
    (reg : ∀ v, Z.Registered v → L)
    (separated : ∀ v s t, ∃ c : L, ∀ r, Z.data v r s t = reg v r * c)
    (z : Z.fibre.Marks) (live : Z.fibre.valid z) :
    (Z.fibre.load z).value ≠ 0 ↔
      (∑ y : ∀ e, Z.A e, ∏ v, reg v (fun i => y (Z.p ⟨v,i⟩).1)) ≠ 0 := by
  choose c eq using fun v : Fin (Fintype.card Z.V) => separated (Z.site.symm v)
    (Z.pureWord v false (z v).2.1) (Z.pureWord v true (z v).2.2)
  have nz (v : Fin (Fintype.card Z.V)) : c v ≠ 0 :=
    right_ne_zero_of_mul ((eq v (Z.regWord v (z v).1)).symm.trans_ne (live v))
  have scaled : (Z.fibre.load z).value =
      Quadratic.Mixed.eval Z.source.p (fun v a => reg (Z.site.symm v) (Z.regWord v a)) * ∏ v, c v := by
    change (∑ y : ∀ e, Z.source.D e, ∏ v : Fin (Fintype.card Z.V),
      Channel.Filtration.Rigid.Pieces.main (Z.fibre.data v) (z v) (Quadratic.Mixed.read Z.source.p y v)) =
      (∑ y : ∀ e, Z.source.D e, ∏ v : Fin (Fintype.card Z.V),
        reg (Z.site.symm v) (Z.regWord v (Quadratic.Mixed.read Z.source.p y v))) * ∏ v, c v
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => eq v _
  rw [scaled,Z.registered_eval reg,mul_ne_zero_iff]
  exact ⟨And.left,fun h => ⟨h,Finset.prod_ne_zero_iff.mpr fun v _ => nz v⟩⟩


end Solver

end Holant.Pauli.Sites.Selection.Plan.Viewed
