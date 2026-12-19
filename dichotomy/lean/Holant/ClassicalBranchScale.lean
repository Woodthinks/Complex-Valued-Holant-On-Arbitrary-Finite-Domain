import Holant.ClassicalTravel

/-! Rescaling each occupied classical branch preserves the exact registered
closure and the actual alternating transfer matrices. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Selection

open Matrix Channel Cook.Directed Change Oracle.Propagation
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}
  {f g : ∀ v,Config (Local I B v) → ℂ}

def BranchScale (W : N.Selection) (f g : ∀ v,Config (Local I B v) → ℂ) : Prop :=
  ∀ v a, ∃ c : ℂ,c ≠ 0 ∧ W.ketAt g v a = c • W.ketAt f v a

namespace BranchScale

variable (h : W.BranchScale f g)
include h

theorem symm : W.BranchScale g f := by
  intro v a
  obtain ⟨b,hb,he⟩ := h v a
  exact ⟨b⁻¹,inv_ne_zero hb,by rw [he,smul_smul,inv_mul_cancel₀ hb,one_smul]⟩

theorem adjust (v : V) (a : W.LabelsAt v) (c : ℂ) :
    ∃ d : ℂ, c • W.ketAt g v a = d • W.ketAt f v a := by
  obtain ⟨b,_,he⟩ := h v a
  exact ⟨c*b,by rw [he,smul_smul]⟩

theorem starts {x : W.Point} (e : W.starts g x) : W.starts f x := by
  obtain ⟨v,a,c,H,i,hi,rfl⟩ := e
  obtain ⟨d,he⟩ := h.adjust v a c
  revert H hi
  rw [he]
  exact fun H hi => ⟨v,a,d,H,i,hi,rfl⟩

theorem link {x y : W.Point} (e : W.link g x y) : W.link f x y := by
  rcases e with e|e|⟨v,a,c,H,i,j,hij,rfl,rfl⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  obtain ⟨d,he⟩ := h.adjust v a c
  revert H hij
  rw [he]
  exact fun H hij => Or.inr (Or.inr ⟨v,a,d,H,i,j,hij,rfl,rfl⟩)

theorem hit {x : W.Point} : W.hit g x ↔ W.hit f x := by
  have hs : W.starts g = W.starts f := funext fun _ => propext ⟨h.starts,h.symm.starts⟩
  have hl : W.link g = W.link f := funext fun _ => funext fun _ => propext ⟨h.link,h.symm.link⟩
  rw [Selection.hit,Selection.hit,hs,hl]

theorem leap {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (e : W.Leap g x y M) : W.Leap f x y M := by
  cases e with
  | pair v a c H i j b Q e =>
    obtain ⟨d,he⟩ := h.adjust v a c
    revert H b Q
    rw [he]
    exact fun H b Q => .pair v a d H i j b Q e

theorem travel {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (e : W.Travel g x y M) : W.Travel f x y M := by
  induction e with
  | refl => exact .refl _
  | cons step _ ih => exact .cons (h.leap step) ih

theorem period {n : ℕ} (p : W.Period f n) : W.Period g n :=
  fun x hx M hm => p x (fun hx' => hx (h.hit.mpr hx')) M (h.travel hm)

end BranchScale
end Holant.Pauli.Sites.Selection
