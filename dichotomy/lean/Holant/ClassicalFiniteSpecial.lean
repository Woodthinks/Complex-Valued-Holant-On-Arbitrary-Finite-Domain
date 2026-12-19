import Holant.ClassicalFiniteAverage
import Holant.SpecializationMatrix

/-!
# Exact algebraic representatives of a finite table

The simultaneous approximants preserve the multiplication equations,
unitarity and all forced zero entries. A nearby representative is reached
by a single nonsingular average.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge Filter Specialization
open scoped Classical Topology

variable {I X : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {p : I → Equiv.Perm I} {s : I → X → X → Bool} {A : I → Op X}

theorem Model.approximate (h : Model p s A) :
    ∀ᶠ k in along, Model p s (fun i => entry k (A i)) := by
  have u : ∀ᶠ k in along, ∀ i, (entry k (A i))ᴴ * entry k (A i) = 1 := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [entry_mul (A i)ᴴ (A i),entry_adj (A i),entry_one (I := X)] with k e g a
    rw [← g,← e,h.unit i,a]
  have m : ∀ᶠ k in along, ∀ i j, entry k (A i) * entry k (A j) = entry k (A (p i j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [entry_mul (A i) (A j)] with k e
    rw [← e,h.mul]
  filter_upwards [u,m,sub_zero] with k uk mk zk
  refine ⟨uk,mk,fun i x y e => ?_⟩
  change sub k (A i x y) = 0
  rw [h.zeros i x y e,zk]

def patch (B : I → Op X) : Set (I → Op X) := {A | IsUnit (avg A B)}

theorem patch_open (B : I → Op X) : IsOpen (patch B) := by
  have hc : Continuous (fun A : I → Op X => avg A B) :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.matrix_mul (continuous_apply i).matrix_conjTranspose
  simp only [patch, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact isOpen_ne_fun hc.matrix_det continuous_const

theorem Model.algebraic [Nonempty I] (h : Model p s A) :
    ∃ B, Model p s B ∧ (∀ i x y, IsAlgebraic ℚ (B i x y)) ∧ A ∈ patch B := by
  have hc : Continuous (fun B : I → Op X => avg A B) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).matrix_mul continuous_const
  have ht : Tendsto (fun k i => entry k (A i)) along (𝓝 A) :=
    tendsto_pi_nhds.mpr fun i =>
      tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => tends (A i x y)
  have hn : (avg A A).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp h.self).ne_zero
  obtain ⟨k,g,hk⟩ := (h.approximate.and
    ((hc.matrix_det.tendsto A).comp ht |>.eventually (eventually_ne_nhds hn))).exists
  exact ⟨_,g,fun i => entry_alg k (A i),(Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hk)⟩

omit [Fintype I] in
theorem model_compact (p : I → Equiv.Perm I) (s : I → X → X → Bool) :
    IsCompact {A | Model p s A} := by
  let : CompactSpace (Rot X) := compact_rot
  let f : (I → Rot X) → I → Op X := fun A i => (A i).val
  have c : Continuous f := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i)
  have h : IsClosed {A | Model p s A} := by
    simp only [show ∀ A, Model p s A ↔ (∀ i, (A i)ᴴ * A i = 1) ∧
      (∀ i j, A i * A j = A (p i j)) ∧
      (∀ i x y, s i x y = false → A i x y = 0) from fun A =>
        ⟨fun g => ⟨g.unit,g.mul,g.zeros⟩,fun ⟨u,m,z⟩ => ⟨u,m,z⟩⟩,
      Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
        (isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_iInter fun _ => ?_))
    · exact isClosed_eq ((continuous_apply i).matrix_conjTranspose.matrix_mul
        (continuous_apply i)) continuous_const
    · exact isClosed_eq ((continuous_apply i).matrix_mul (continuous_apply j))
        (continuous_apply _)
    · exact isClosed_eq ((continuous_apply i).matrix_elem x y) continuous_const
  refine (isCompact_range c).of_isClosed_subset h ?_
  exact fun _ h => ⟨h.rot,rfl⟩

end FiniteForm

end Holant.Pauli

