import Holant.ResidueRegisteredReached
import Holant.ResidueRegisteredUnion
import Holant.ClassicalRouteAnchor
import Holant.ClassicalRouteVector

/-! Combining the finitely many local witnesses of reachability. The
union uses products of range projections on a single control register. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} (W : N.Profile p) (i : W.L.I)

variable [DecidableEq D] [Nonempty D] [∀ q,DecidableEq (B q)] (H : Physical S)

include H in
theorem realize_reached (target : W.Point → Prop)
    (base : Nonempty W.J → ∃ m : W.J → Prop, (∀ j,m j → target ⟨j,i⟩) ∧ W.Realizes i m)
    (cover : ∀ j,target ⟨j,i⟩ → W.Reached target ⟨j,i⟩) :
    W.Realizes i (fun j => target ⟨j,i⟩) := by
  by_cases present : Nonempty W.J
  · have step (t : Finset W.J) : ∃ m : W.J → Prop, (∀ j,m j → target ⟨j,i⟩) ∧
        W.Realizes i m ∧ ∀ j ∈ t,target ⟨j,i⟩ → m j := by
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨m,small,yes⟩ := base present
        exact ⟨m,small,yes,fun _ h => (Finset.notMem_empty _ h).elim⟩
      | @insert a t _ ih =>
        obtain ⟨m,small,yes,all⟩ := ih
        by_cases ha : target ⟨a,i⟩
        · obtain ⟨r,at_a,part,hr⟩ := cover a ha
          refine ⟨fun j => m j ∨ r j,fun j h => h.elim (small j) (part j),
            W.realize_union i H yes hr,?_⟩
          intro j mem ok
          rcases Finset.mem_insert.mp mem with rfl|h
          · exact Or.inr at_a
          · exact Or.inl (all j h ok)
        · refine ⟨m,small,yes,?_⟩
          intro j mem ok
          rcases Finset.mem_insert.mp mem with rfl|h
          · exact (ha ok).elim
          · exact all j h ok
    obtain ⟨m,small,yes,all⟩ := step Finset.univ
    have eq : m = fun j => target ⟨j,i⟩ :=
      funext fun j => propext ⟨small j,all j (Finset.mem_univ j)⟩
    exact eq ▸ yes
  · let mark : ∀ j,target ⟨j,i⟩ → W.Marked j i := fun j => (present ⟨j⟩).elim
    refine ⟨mark,?_⟩
    let code : Display.Code S (N.position p) W.E := ⟨W.panel.sectors,W.panel.gate⟩
    have gate := W.L.matrixSector_control H code i (W.gates {i})
    have raw := Route.vectorize H code gate
    have eq : W.mask i (fun j => target ⟨j,i⟩) mark =
        fun j => Matrix.vecMulVec (pack (W.L.matrixSector i j)) (star (pack (W.L.matrixSector i j))) :=
      funext fun j => (present ⟨j⟩).elim
    rw [eq]
    exact raw

end Holant.Pauli.Sites.Profile
