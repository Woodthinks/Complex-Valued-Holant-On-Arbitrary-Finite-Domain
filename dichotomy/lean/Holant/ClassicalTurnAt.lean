import Holant.ClassicalTurnWeight

/-!
# Comparing the original ket, positive tilt, and phase shifts

The identity holds entry by entry, so it also identifies the live
branches at every intermediate weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Slot.Toral Channel.Saturation Channel.Filtration.Local Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} (A : W.Diagonal r) {v : V} (a : W.LabelsAt v)
  (w t : Directions (r.localDirections v)) (H : Physical S)


include H in
theorem adjusted_formula :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x,
      Change.Torus.turn (basisAt A a)
        (Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a) x =
      c * (∏ i, weightAt A a w t i (x i)) *
        Change.Torus.turn (basisAt A a) (W.ketAt N.ket v a) x := by
  obtain ⟨c,hc,hg⟩ := branch_multiplier A a w t H
  refine ⟨c * r.c v,mul_ne_zero hc (r.hc v),fun x => ?_⟩
  have h := Slot.Array.weight_view (W.grids v) a (fun j => (A ⟨v,j⟩).F (a j))
    (fun j => N.rotated r.Q ⟨v,j⟩)
    (Change.Torus.turn (System.localQ r.Q v) (N.rescaled r.c v))
    (Change.Torus.turn (System.localQ r.Q v) (r.phased w t))
    _ (r.read_phased w t) x _ (hg x)
  rw [← r.in_axes,← r.in_axes] at h
  have he : kron (N.maps v) *ᵥ N.rescaled r.c v = r.c v • N.ket v := by
    rw [rescaled,Matrix.mulVec_smul]
    exact congrArg (r.c v • ·) (N.local_restore v)
  rw [he] at h
  have hs : Slot.Array.localKet (W.grids v) (r.c v • N.ket v) a =
      r.c v • W.ketAt N.ket v a := Matrix.mulVec_smul _ _ _
  rw [hs,map_smul,Pi.smul_apply,smul_eq_mul] at h
  exact h.trans (by change c * (∏ i, weightAt A a w t i (x i)) *
    (r.c v * Change.Torus.turn (basisAt A a) (W.ketAt N.ket v a) x) = _; ring)

include H A in
theorem shifted_change :
    ProductChange (W.ketAt N.ket v a)
      (Slot.Array.localKet (W.grids v) (r.rotatedInput w t) a) := by
  obtain ⟨c,hc,he⟩ := adjusted_formula A a w t H
  exact ProductChange.rotated (basisAt A a) (weightAt A a w t)
    (fun _ _ => Slot.Toral.weight_ne _ _) c hc he

omit [DecidableEq D] in
theorem phase_zero :
    r.rotatedInput w 0 = r.expanded w := by
  have e : r.phased w 0 = r.output w := by
    have h : Change.Torus.turn (System.localQ r.Q v) (r.phased w 0) =
        Change.Torus.turn (System.localQ r.Q v) (r.output w) := by
      funext x
      rw [r.read_phased,r.output_read]
      simp [Toral.multiplier,angleUnit]
    exact (Change.Torus.back _ _).symm.trans ((congrArg
      (fun f => kron (fun i => (System.localQ r.Q v i).val) *ᵥ f) h).trans (Change.Torus.back _ _))
  rw [Toral.rotatedInput,e,Toral.expanded]

include H A in
theorem filter_change :
    ProductChange (W.ketAt N.ket v a)
      (Slot.Array.localKet (W.grids v) (r.expanded w) a) := by
  rw [← phase_zero w]
  exact shifted_change A a w _ H

end Sites.Selection

end Holant.Pauli

