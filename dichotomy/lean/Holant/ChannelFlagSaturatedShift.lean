import Holant.ChannelFlagSaturatedEdge

/-! Every prescribed phase at a single incidence extends over its local ket. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli.Sites.Toral
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge Finset
open Holant.Pauli.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Local Channel.Saturation
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)} (r : N.Toral)


variable {v : V}
open Change.Torus

theorem gauge_shift (i : I v) (z : r.AxisAngle ⟨v,i⟩) :
    ∃ (y : ∀ j : I v,r.AxisAngle ⟨v,j⟩) (d : ℝ), y i = z ∧
      ∀ x, turn (System.localQ r.Q v) (N.rescaled r.c v) x ≠ 0 →
        (∑ j,(y j).val (x j)) = d := by
  by_cases hi : ∃ j,j ≠ i
  · obtain ⟨y,hy,he,hs⟩ := (r.frames.1 v).stabilizes i hi z.val z.property
    exact ⟨fun j => ⟨y j,hy j⟩,0,Subtype.ext he,hs⟩
  let y := Function.update (0 : ∀ j : I v,r.AxisAngle ⟨v,j⟩) i z
  have hy : y i = z := Function.update_self _ _ _
  refine ⟨y,z.val (Classical.arbitrary _),hy,fun x _ => ?_⟩
  rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ h => (hi ⟨j,h⟩).elim),hy]
  exact congrArg z.val (((r.L.spot v).lonely i hi).elim _ _)

theorem phase_shift (i : I v) (t : Directions (r.localDirections v)) (z : r.AxisAngle ⟨v,i⟩) :
    ∃ (y : r.PhaseList) (d : ℝ), y ⟨v,i⟩ = z ∧
      ∀ x, turn (System.localQ r.Q v) (N.rescaled r.c v) x ≠ 0 →
        (∑ j,(y ⟨v,j⟩).val (x j)) = d + ∑ j,r.angles t j (x j) := by
  let a : ∀ j : I v,r.AxisAngle ⟨v,j⟩ := fun j => ⟨r.angles t j,(t j).property⟩
  obtain ⟨y,d,he,hs⟩ := r.gauge_shift i (z - a i)
  let b := Function.update (0 : ∀ u,∀ j : I u,r.AxisAngle ⟨u,j⟩) v (y + a)
  have hb : b v = y + a := Function.update_self _ _ _
  refine ⟨fun p => b p.1 p.2,d,?_,fun x hx => ?_⟩
  · change b v i = _
    rw [hb,Pi.add_apply,he,sub_add_cancel]
  change (∑ j,(b v j).val (x j)) = _
  rw [hb,← hs x hx,← sum_add_distrib]
  rfl

end Holant.Pauli.Sites.Toral
