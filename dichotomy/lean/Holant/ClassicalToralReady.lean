import Holant.ClassicalToralShift
import Holant.ClassicalProbeBound

/-!
# Reusing a complete selection after a physical product change

The filtered network can be tested without a new refinement. Indeed
each cut of a nonzero branch is matched by the ordinary test, and its
ranks already force terminality.
-/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

namespace Change

open Bundle

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f g : Config D → ℂ} (h : ProductChange f g)

include h in
omit [∀ i, Nonempty (D i)] in
theorem ProductChange.scaled {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    ProductChange (c • f) (d • g) := by
  obtain ⟨U,V,b,hb,hu,rfl⟩ := h
  refine ⟨U,V,d * b * c⁻¹,mul_ne_zero (mul_ne_zero hd hb) (inv_ne_zero hc),hu,?_⟩
  rw [Matrix.mulVec_smul,smul_smul,smul_smul,mul_assoc _ c⁻¹,inv_mul_cancel₀ hc,mul_one]

include h in
theorem ProductChange.ready (a : Ready f) (b : NormOne g)
    (hm : ∀ i (s : Finset I) (hi : i ∉ s),
      Matched (reduced g ((view D s).add i hi))) :
    Ready g := by
  refine ⟨b,?_,?_⟩
  · intro i
    apply Assembly.faithful (reduced_psd _ _)
    exact (h.rank _).trans (Matrix.rank_of_isUnit _ (a.full i).isUnit)
  intro i s hi Y hY A
  apply Terminal.bundle (A := view D s)
  apply MatchedSpace.terminal_of_ratio (hm i s hi)
  rw [first,rest,h.rank,h.rank,h.rank]
  have r := (a.terminal i s hi (view D s)).ratio
  rwa [first,rest] at r

end Change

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

theorem CompleteAt.lift (hf : W.CompleteAt f) (H : Physical S) (hw : W.Qualified A R)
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
  exact Mass.local_matched (W.grids v) (A := A) (R := fun i => R ⟨v,i⟩)
    (K := fun i => N.active ⟨v,i⟩) H (hg v) (fun t => (hw ⟨v,t⟩).1)
    (fun t => (W.item ⟨v,t⟩).gates) a (hd a) (hu a ha)

end Sites.Selection

end Holant.Pauli

