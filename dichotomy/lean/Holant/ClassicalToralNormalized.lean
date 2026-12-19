import Holant.ClassicalToralFamily
import Holant.ClassicalToralParallel
import Holant.ClassicalToralFits

/-!
# Simultaneous unitary normalization of all paired passages

There is one correction of the tilt, chosen before any branch,
factorization or frame. Every pure-pair factor of the corrected model
is now proportional to a unitary.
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


variable (h : W.CompleteAt (filteredAt r w))

include H hw hz h in
theorem corrected_pair {c : ℂ} (g : Change.Ready (c • W.ketAt (corrected r w z) v a))
    {i j : W.Positions v} (e : g.Bond i j)
    (Q : Change.Paired (c • W.ketAt (corrected r w z) v a) i j) :
    Slot.Toral.Proportional Q.W := by
  have hg : c • W.ketAt (corrected r w z) v a ≠ 0 := by
    intro he
    have hn := g.normalized
    rw [he] at hn
    simp [Change.NormOne] at hn
  have hc : c ≠ 0 := fun he => hg (by rw [he,zero_smul])
  have ht := changed a H hw hz
  have hf : W.ketAt (filteredAt r w) v a ≠ 0 :=
    fun he => hg (by rw [ht.zero he,smul_zero])
  obtain ⟨d,hd,hr⟩ := h v
  have hu := hr a hf
  have hb : hu.Bond i j := ⟨e.1,e.2.1,
    ((ht.scaled (hd a) hc).rank (Change.Bundle.view (W.Row v a) {j,i})).symm.trans e.2.2⟩
  obtain ⟨P⟩ := hb.extract
  obtain ⟨M,hp,b,_,ha,hq⟩ := roots_at a H hw hz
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

omit [DecidableEq D] in
theorem opposite_unit {t : N.Sources} {U : N.Profile t.val} {L : N.Profile (N.σ t.val)}
    (e : L = U.reverse (t := t)) (x : U.Point) :
    Slot.Toral.Proportional (Profile.wire t e x) ∧
      Slot.Toral.Proportional (Profile.wire t e x)ᵀ := by
  subst L
  change Slot.Toral.Proportional (1 : Op (U.Fiber x)) ∧
    Slot.Toral.Proportional (1 : Op (U.Fiber x))ᵀ
  rw [Matrix.transpose_one]
  exact and_self_iff.mpr ⟨1,one_pos,by simp,by simp⟩

include H hw hz h in
theorem Passage.normalized {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (p : W.Passage (corrected r w z) x y M) : Slot.Toral.Proportional M := by
  cases p with
  | forward t u => exact (opposite_unit (W.dual t) u).1
  | backward t u => exact (opposite_unit (W.dual t) u).2
  | pair v a c g i j e Q => exact corrected_pair a H hw hz h g e Q

end Sites.Selection

end Holant.Pauli

