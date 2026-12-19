import Holant.ChannelFlagBooksSelect
import Holant.ChannelFlagSurveyKets

/-! The product of registered and unregistered projective forms is itself
a bounded local list, even when pure pairs vary with the choice of sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Plan.Viewed
variable {Z : Set ℂ} {n : ℕ} (h : Selected K F f J)
  (H : Holant.Pauli.Physical S) (hf : N.Prepared f n Z) (v : V) (a : W.LabelsAt v)
  {c : ℂ} {hr : Ready (c • W.ketAt f v a)} (Q : hr.Family)
  {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0)


include h H hf hz in
theorem Selected.retained :
    let s := W.retainedAt f v a
    let R := W.compatibleSet f v a hr
    let V := fun i => (rowFrame F v a i).val
    ∃ b : ℂ,b ≠ 0 ∧ ∀ x,b * (sliceFrame s V *ᵥ R.registered Q z) x ∈
      (FiniteForm.registered M n n).values := by
  obtain ⟨b,g,hb,he,hg⟩ := finite_registered K H hf v a Q hz
  have eq : (fun i : W.retainedAt f v a => rowFrame F v a i.val) =
      retainedFrame K H hf v a := by
    funext i
    exact h.1 (W.point v a i.val) ((W.retained_iff f v a i.val).mp i.property)
      ((W.keep_iff v a i.val).mp (W.contains f H hf.available v a i.property))
  change FiniteForm.frame (retainedFrame K H hf v a) *ᵥ
    (W.compatibleSet f v a hr).registered Q z = b • g at he
  rw [← eq] at he
  exact ⟨b⁻¹,inv_ne_zero hb,fun x =>
    (congrArg (fun w => w ∈ (FiniteForm.registered M n n).values)
      ((congrArg (b⁻¹ * ·) (congrFun he x)).trans (inv_mul_cancel_left₀ hb _))).mpr (hg x)⟩

omit [DecidableEq D] in
include h in
theorem Selected.unretained (p : hr.LeftOut (W.retainedAt f v a)) :
    let V := fun i => (rowFrame F v a i).val
    ∃ b : ℂ,b ≠ 0 ∧ ∀ i j,b * moved Q V p.val i j ∈ J.values := by
  have hp : W.Passage f (W.point v a p.val.val.1) (W.point v a p.val.val.2)
      (Q p.val).W := .pair v a c hr _ _ p.val.property.1 (Q p.val)
  exact h.2 _ _ _ hp (fun t => p.property ((W.retained_iff f v a p.val.val.1).mpr t))

include hf in
theorem count_leftover (hr : Ready (c • W.ketAt f v a)) :
    Fintype.card (hr.LeftOut (W.retainedAt f v a)) ≤ n := by
  let e := (W.compatibleSet f v a hr).position
  let u : hr.LeftOut (W.retainedAt f v a) → W.Positions v :=
    fun p => e (.inr (p,false))
  have he : Function.Injective u := by
    intro i j hij
    exact (Prod.mk.inj (Sum.inr.inj (e.injective hij))).1
  refine (Fintype.card_le_of_injective u he).trans ?_
  rw [Fintype.card_sigma]
  exact (sum_le_sum (fun i _ => (W.item ⟨v,i⟩).capacity)).trans (hf.slots v)

end Holant.Pauli.Sites.Selection
