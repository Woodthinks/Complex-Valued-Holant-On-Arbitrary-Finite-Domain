import Holant.ClassicalToralAt
import Holant.ClassicalToralGrouped
import Holant.ClassicalToralInverse

/-!
# One family of normalizers per physical block

Collecting the restrictions of the inverse fourth roots supplies a
product filter on every local branch. Its factors are inverse fourth
roots of the one-position densities, up to common scalars.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Classical

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} {v : V} (a : W.LabelsAt v)
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D}
  {w z : ∀ v, Directions (r.localDirections v)}
  (H : Physical S) (hw : W.ReplayedAt A R (filteredAt r w))
  (hz : ∀ v, r.Corrects (w v) (z v))


abbrev corrected (r : N.Toral) (w z : ∀ v, Directions (r.localDirections v)) :=
  filteredAt r (fun v => r.adjust (w v) (z v))

include H hw hz in
theorem roots_at :
    ∃ (M : ∀ t, Op (W.Row v a t)) (hp : ∀ t, (M t).PosDef) (c : ℂ), c ≠ 0 ∧
      W.ketAt (corrected r w z) v a = c •
        (kron (fun t => powerAt (hp t).posSemidef (-(1/4))) *ᵥ W.ketAt (filteredAt r w) v a) ∧
      (W.ketAt (filteredAt r w) v a ≠ 0 → ∀ t, ∃ d : ℂ, 0 < d ∧
        reduced (W.ketAt (filteredAt r w) v a) (Change.Bundle.one (W.Row v a) t) = d • M t) := by
  have hf := (r.output_available H (w v)).source
  have hg (t : I v) :=
    Filtration.Positive.incidence (W.item ⟨v,t⟩).L H (r.density_pos (w v) t)
      ((Assembly.single (N.P v) t).marginal hf)
      (W.item ⟨v,t⟩).panel.sectors (W.item ⟨v,t⟩).panel.gate
      ((W.item ⟨v,t⟩).panel.total.symm ▸ r.expanded_support (w v) t)
      (fun i => (W.item ⟨v,t⟩).gates {i}) (a t)
  choose b M hp hb he hi using hg
  let P := fun t : W.Positions v => M t.1 t.2
  let d := fun t => powerSpecialization (-(1/4)) (b t)
  refine ⟨P,fun t => hp t.1 t.2,star (∏ t, d t),?_,?_,?_⟩
  · exact star_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun t _ =>
      (Filtration.Positive.positive_specialization (hb t) _).ne')
  · change Slot.Array.localKet (W.grids v) (r.expanded _) a = _
    rw [r.expanded_adjust _ _ (hz v)]
    exact Slot.Array.restricted_filter (W.grids v) a
      (fun t => powerAt (r.density_pos (w v) t) (-(1/4)))
      (fun t => powerAt (hp t.1 t.2).posSemidef (-(1/4))) d _
      (fun t => (powerAt_pos _ _).isHermitian.eq) (fun t => (powerAt_pos _ _).isHermitian.eq)
      (fun t => hi t _)
  rintro ha ⟨t,i⟩
  exact Filtration.Positive.licensed_axis (W.grids v) a t i
    (A := A) (R := fun i => R ⟨v,i⟩) (K := fun i => N.active ⟨v,i⟩)
    H hf (fun i => (hw.qualified ⟨v,i⟩).1) (r.expanded_support (w v))
    (hw.supports v t) ha (hp t) (he t)

include H hw hz in
theorem changed :
    ProductChange (W.ketAt (filteredAt r w) v a) (W.ketAt (corrected r w z) v a) := by
  obtain ⟨M,hp,c,hc,e,_⟩ := roots_at a H hw hz
  refine ⟨_,(fun t => powerAt (hp t).posSemidef (1/4)), c,hc,?_,e⟩
  intro t
  rw [powerAt_mul,add_neg_cancel,powerAt_zero (hp t)]

include H hw hz in
theorem corrected_ready (h : W.CompleteAt (filteredAt r w)) :
    W.CompleteAt (corrected r w z) :=
  h.lift H hw.qualified (fun v => (r.output_available H (r.adjust (w v) (z v))).source)
    (fun _ a => changed a H hw hz)

end Sites.Selection

end Holant.Pauli

