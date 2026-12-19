import Holant.ChannelFlagBooksProjective

/-! One scalar controls all entries of a local tensor with a prescribed
tuple of classical sectors. -/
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


def projectiveList (M J : FiniteForm.Menu) (n : ℕ) : FiniteForm.Menu :=
  (FiniteForm.registered M n n).mul (J.products n)

include h H hf Q hz in
theorem Selected.projective :
    ∃ b : ℂ,b ≠ 0 ∧ ∀ x,b * Plan.Viewed.ket F f v a x ∈ (projectiveList M J n).values := by
  let s := W.retainedAt f v a
  let R := W.compatibleSet f v a hr
  let V := fun i => (rowFrame F v a i).val
  obtain ⟨b,hb,he⟩ := h.retained H hf v a Q hz
  choose u hu hm using h.unretained v a Q
  have hc := left_ne_zero_of_mul (show c * W.ketAt f v a z ≠ 0 from hz)
  refine ⟨c * b * ∏ p,u p,mul_ne_zero (mul_ne_zero hc hb)
    (prod_ne_zero_iff.mpr fun p _ => hu p),fun x => ?_⟩
  have hj := FiniteForm.Menu.prod (fun p => hm p (x p.val.val.1) (x p.val.val.2))
    (count_leftover hf v a hr)
  refine ⟨_,he (fun i => x i.val),_,hj,?_⟩
  change (b * (sliceFrame s V *ᵥ R.registered Q z) (fun i => x i.val)) *
    (∏ p : hr.LeftOut s,u p * moved Q V p.val (x p.val.val.1) (x p.val.val.2)) =
    c * b * (∏ p,u p) * (kron V *ᵥ W.ketAt f v a) x
  rw [prod_mul_distrib,R.rotated_smul Q z hz V x]
  exact (show ∀ a d : ℂ,b * a * ((∏ p,u p) * d) =
      c * b * (∏ p,u p) * (c⁻¹ * a * d) from fun a d => by
        rw [show c * b * (∏ p,u p) * (c⁻¹ * a * d) =
          (c * c⁻¹) * (b * a * ((∏ p,u p) * d)) by ring,mul_inv_cancel₀ hc,one_mul]) _ _

include h H hf in
theorem Selected.nonzero (hc : W.CompleteAt f) (hn : Plan.Viewed.ket F f v a ≠ 0) :
    ∃ b : ℂ,b ≠ 0 ∧ ∀ x,b * Plan.Viewed.ket F f v a x ∈ (projectiveList M J n).values := by
  have ha : W.ketAt f v a ≠ 0 := fun e => hn (by rw [Plan.Viewed.ket,e,Matrix.mulVec_zero])
  obtain ⟨u,_,hh⟩ := hc v
  let g := hh a ha
  obtain ⟨t,ht⟩ := g.anchor
  exact h.projective H hf v a g.factors ht

end Holant.Pauli.Sites.Selection
