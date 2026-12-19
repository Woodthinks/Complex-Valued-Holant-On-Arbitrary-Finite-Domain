import Holant.ClassicalFlowPotential

/-!
# Every unregistered traversal extends to an alternating cycle
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}


def Recurrent (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) : Prop :=
  ∀ x y, ¬ W.hit f x → ∀ M, W.Leap f x y M → ∃ P, W.Travel f y x P

variable {f : ∀ v, Config (Local I B v) → ℂ}
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem Leap.hit (g : W.Leap f x y M) : W.hit f x ↔ W.hit f y := by
  cases g with
  | pair v a c h i j e Q m =>
    rw [← m.hit f]
    have ht := (Oracle.Propagation.closed (W.starts f) (W.link f)).2
    exact ⟨fun k => ht _ _ k (.inr (.inr ⟨v,a,c,h,i,j,e,rfl,rfl⟩)),
      fun k => ht _ _ k (.inr (.inr ⟨v,a,c,h,j,i,e.flip,rfl,rfl⟩))⟩

theorem Travel.hit (g : W.Travel f x y M) : W.hit f x ↔ W.hit f y := by
  induction g with
  | refl => exact Iff.rfl
  | cons h _ ih => exact h.hit.trans ih

def reaches (W : N.Selection) (f : ∀ v, Config (Local I B v) → ℂ) (x y : W.Point) : ℂ :=
  if ∃ M, W.Travel f x y M then 1 else 0

theorem reaches_potential (hx : ¬ W.hit f x) : W.Potential f (W.reaches f x) where
  off y hy := by
    apply ite_eq_right
    exact fun ⟨_,g⟩ => hx (g.hit.mpr hy)
  along y z M g := by
    unfold reaches
    split
    · rename_i h
      obtain ⟨U,hu⟩ := h
      rw [ite_eq_left (show ∃ P, W.Travel f x z P from ⟨_,hu.append g.travel⟩)]
    split
    · exact zero_le_one
    exact le_rfl

variable [∀ p, DecidableEq (B p)]

theorem recurrent (hb : W.SameBranches f) (hf : W.CompleteAt f) : W.Recurrent f := by
  intro x y hx M h
  have hy := mt h.hit.mpr hx
  have he := (reaches_potential hy).constant hb hf h
  by_contra! g
  have hn : ¬ ∃ P, W.Travel f y x P := not_exists.mpr g
  have h0 : ∃ P, W.Travel f y y P := ⟨_,.refl y⟩
  rw [reaches,reaches,ite_eq_right hn,ite_eq_left h0] at he
  exact zero_ne_one he

end Sites.Selection

end Holant.Pauli

