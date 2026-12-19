import Holant.ClassicalScanProbe
import Holant.ClassicalToralNormalized

/-!
# Normalizing the slots of a stationary scan

Only the saturation of projected branches and the full conditional
certificates survive as hypotheses of the geometric normalization.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Pauli

open Matrix Channel
open scoped ComplexOrder Kronecker MatrixOrder Classical

namespace Sites.Selection

open Cook.Directed Conditional Slot Change Assembly Replay

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} {W : N.Selection}
  {f g : ∀ v, Config (Local I B v) → ℂ}
  {A : Audience α D} {R : ∀ p, Placement α D (B p)}

theorem CompleteAt.lift_physical (hf : W.CompleteAt f) (H : Physical S)
    (hg : ∀ v, Available (N.P v) S (g v))
    (h : ∀ v a, ProductChange (W.ketAt f v a) (W.ketAt g v a)) :
    W.CompleteAt g := by
  intro v
  obtain ⟨c,hc,hf'⟩ := hf v
  have hn (a : W.LabelsAt v) :
      ∃ d : ℂ, d ≠ 0 ∧ (W.ketAt g v a ≠ 0 → NormOne (d • W.ketAt g v a)) := by
    by_cases ha : W.ketAt g v a = 0
    · exact ⟨1,one_ne_zero,fun e => (e ha).elim⟩
    obtain ⟨d,hd,hu⟩ := normalize ha
    exact ⟨d,hd,fun _ => hu⟩
  choose d hd hu using hn
  refine ⟨d,hd,fun a ha => ?_⟩
  apply ((h v a).scaled (hc a) (hd a)).ready (hf' a (fun hz => ha ((h v a).zero hz))) (hu a ha)
  exact Mass.Scan.local_matched (W.grids v)
    (K := fun i => N.active ⟨v,i⟩) H (hg v) (fun t => (W.item ⟨v,t⟩).panel)
    (fun t => (W.item ⟨v,t⟩).gates) a (hd a) (hu a ha)

end Sites.Selection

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
  (H : Physical S) (hw : W.FullAt (filteredAt r w))
  (hz : ∀ v, r.Corrects (w v) (z v))


include H hw hz in
theorem full_roots :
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
  exact Slot.Array.Saturated.axis (W.grids v) a t i
    (K := fun i => N.active ⟨v,i⟩)
    H hf (fun i => (W.item ⟨v,i⟩).panel) (r.expanded_support (w v))
    (hw v t) ha (hp t) (he t)

include H hw hz in
theorem full_change :
    ProductChange (W.ketAt (filteredAt r w) v a) (W.ketAt (corrected r w z) v a) := by
  obtain ⟨M,hp,c,hc,e,_⟩ := full_roots a H hw hz
  refine ⟨_,(fun t => powerAt (hp t).posSemidef (1/4)), c,hc,?_,e⟩
  intro t
  rw [powerAt_mul,add_neg_cancel,powerAt_zero (hp t)]

include H hw hz in
theorem FullAt.corrected_ready (h : W.CompleteAt (filteredAt r w)) :
    W.CompleteAt (corrected r w z) :=
  h.lift_physical H (fun v => (r.output_available H (r.adjust (w v) (z v))).source)
    (fun _ a => full_change a H hw hz)

variable (h : W.CompleteAt (filteredAt r w))

include H hw hz h in
theorem full_pair {c : ℂ} (g : Change.Ready (c • W.ketAt (corrected r w z) v a))
    {i j : W.Positions v} (e : g.Bond i j)
    (Q : Change.Paired (c • W.ketAt (corrected r w z) v a) i j) :
    Slot.Toral.Proportional Q.W := by
  have hg : c • W.ketAt (corrected r w z) v a ≠ 0 := by
    intro he
    have hn := g.normalized
    rw [he] at hn
    simp [Change.NormOne] at hn
  have hc : c ≠ 0 := fun he => hg (by rw [he,zero_smul])
  have ht := full_change a H hw hz
  have hf : W.ketAt (filteredAt r w) v a ≠ 0 :=
    fun he => hg (by rw [ht.zero he,smul_zero])
  obtain ⟨d,hd,hr⟩ := h v
  have hu := hr a hf
  have hb : hu.Bond i j := ⟨e.1,e.2.1,
    ((ht.scaled (hd a) hc).rank (Change.Bundle.view (W.Row v a) {j,i})).symm.trans e.2.2⟩
  obtain ⟨P⟩ := hb.extract
  obtain ⟨M,hp,b,_,ha,hq⟩ := full_roots a H hw hz
  let U := fun t => powerAt (hp t).posSemidef (-(1/4))
  have ev : c • W.ketAt (corrected r w z) v a =
      (c * b * (d a)⁻¹) • (kron U *ᵥ (d a • W.ketAt (filteredAt r w) v a)) := by
    rw [ha,Matrix.mulVec_smul,smul_smul,smul_smul,mul_assoc _ (d a)⁻¹,
      inv_mul_cancel₀ (hd a),mul_one]
  have rays (t : W.Positions v) : ∃ q : ℂ, 0 < q ∧
      reduced (d a • W.ketAt (filteredAt r w) v a) (Change.Bundle.one (W.Row v a) t) =
        q • M t := by
    obtain ⟨q,hq',he⟩ := hq hf t
    exact ⟨_,mul_pos (Slot.Array.scaled (hd a)) hq',by
      rw [reduced_scale,he,smul_smul]⟩
  obtain ⟨_,hi,ei⟩ := rays i
  obtain ⟨_,hj,ej⟩ := rays j
  have hm : Slot.Toral.Proportional (P.transformed U) :=
    P.proportional (hp i) (hp j) hi hj ei ej
  obtain ⟨d',hd',e'⟩ := P.parallel Q U hg ev
  rw [e']
  exact hm.scale hd'

include H hw hz h in
theorem Passage.scaled_unit {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (p : W.Passage (corrected r w z) x y M) : Slot.Toral.Proportional M := by
  cases p with
  | forward t u => exact (opposite_unit (W.dual t) u).1
  | backward t u => exact (opposite_unit (W.dual t) u).2
  | pair v a c g i j e Q => exact full_pair a H hw hz h g e Q

end Sites.Selection


end Holant.Pauli

