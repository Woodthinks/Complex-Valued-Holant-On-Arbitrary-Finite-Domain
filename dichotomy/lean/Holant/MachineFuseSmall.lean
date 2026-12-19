import Holant.MachineFuseEndpoint
import Holant.ClassicalProbeModels

/-!
# Registration of every unpaired position

The one-dimensional chart gives one line, represented by its
support projection on the ambient wires. For larger dimensions the
rank test gives the hypotheses of conditional Pauli registration.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli
open Matrix Channel Cook.Directed Physical
open scoped Kronecker

namespace History
variable {C D X A B : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle C} {S : Set (Gate G D)} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {P : Placement C D X} {h : History S}

theorem Has.line {M : Op X} (g : h.Has P M) (H : Physical S) :
    h.Has (matrices P) (outer M) := by
  have f := g.pair H (h.one H P.dual)
  rw [← Link.prepare]
  exact (f.mul (h.constant H (H.wire P))).mul (f.adjoint H)

theorem singleton [Subsingleton A] (H : Physical S) {U : Matrix X (A × B) ℂ}
    (g : h.Has P (U * Uᴴ)) : h.Registered P U := by
  let t := Projective.trivial A
  refine ⟨1,inferInstance,t,(Fintype.card_fin 1).symm.trans t.cardinality,?_⟩
  apply (copied_iff U t).mpr
  have a := g.line H
  change h.Copies P (fun _ : Fin 1 => Slot.action U 1)
  simp only [Slot.action_one,Copies,Register.control,Function.comp_apply,Fin.sum_univ_one]
  exact a.pair H a

end History

namespace Sites.Selection
open Conditional Slot Change Assembly
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (H : Physical S) (v : V) (a : W.LabelsAt v)
  {f : ∀ v, Config (Local I B v) → ℂ} (avail : Available (N.P v) S (f v))

include avail in
theorem all_free {c : ℂ} (hr : Ready (c • W.ketAt f v a)) (j : W.Positions v)
    (hf : hr.Free j) :
    (W.history H v a).Registered (arena (N.P v)) (Slot.chart (W.localChart v a) j) := by
  by_cases hd : 1 < hr.ranks.dim j
  · exact W.registeredAt H v a avail hr j hd (hr.free_unpaired hf hd)
  have hu : Fintype.card (W.Row v a j) ≤ 1 := le_of_not_gt hd
  let _ : Subsingleton (W.Row v a j) := Fintype.card_le_one_iff_subsingleton.mp hu
  apply History.singleton H
  rw [Slot.chart_support,localChart]
  have g : Slot.Array.chart (W.grids v) a * (Slot.Array.chart (W.grids v) a)ᴴ =
      family (W.E v) a := (Slot.Array.grid (W.grids v)).supp a
  rw [g]
  exact (W.history H v a).has

end Sites.Selection
end Holant.Pauli
