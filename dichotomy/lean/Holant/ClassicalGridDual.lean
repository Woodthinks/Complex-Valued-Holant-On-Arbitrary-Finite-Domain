import Holant.ClassicalGridCost

/-!
# The dual grid on the opposite end of a physical edge

The inclusion matrices are conjugated. Opposite transfers send
exchange gates to exchange gates and preserve the minimum, including
for a physical edge returning to the same vertex.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X Y J Z : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype Z]
  {E : J → Op X} {F : J → Op Y} {e : X ≃ Y} (L : Grid E)

omit [Fintype X] [Fintype Y] in
theorem reverse_expand (e : X ≃ Y) (U : Matrix X Z ℂ) (A : Op Z) :
    expand (Sites.reverse e U) Aᵀ = mirror e (expand U A) := by
  ext x y
  simp only [Sites.reverse,mirror,Channel.expand,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.conjTranspose_apply,Matrix.submatrix_apply,Equiv.refl_apply,star_star]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype Y] [Fintype J] in
theorem reverse_exchange (e : X ≃ Y) (j : J) (s : Finset L.I) :
    exchange (Sites.reverse e (L.V j)) s = mirror (e.prodCongr e) (exchange (L.V j) s) := by
  have hh : (Sites.reverse e (L.V j)) ⊗ₖ (Sites.reverse e (L.V j)) =
      Sites.reverse (e.prodCongr e) (L.V j ⊗ₖ L.V j) := by
    ext ⟨x,y⟩ ⟨a,b⟩
    simp [Sites.reverse]
  have he : (flipGate (swap (L.T j) s))ᵀ = flipGate (swap (L.T j) s) := by
    ext a b
    have h : swap (L.T j) s b = a ↔ swap (L.T j) s a = b :=
      ((swap (L.T j) s).eq_symm_apply).symm.trans eq_comm
    simp only [Matrix.transpose_apply,flipGate,Matrix.of_apply]
    exact if_congr h rfl rfl
  rw [exchange,exchange,hh,← reverse_expand,he]

def turn (h : ∀ j, F j = mirror e (E j)) : Grid F where
  I := L.I
  T := L.T
  V j := Sites.reverse e (L.V j)
  iso j := Sites.reverse_iso _ (L.iso j)
  supp j := by rw [Sites.reverse_proj,L.supp,h]; rfl

theorem gate_turn (h : ∀ j, F j = mirror e (E j)) (s : Finset L.I) :
    (L.turn h).gate s = mirror (e.prodCongr e) (L.gate s) := by
  unfold Grid.gate
  rw [← mirror_sum]
  exact Finset.sum_congr rfl fun j _ => L.reverse_exchange e j s

variable {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {P : Placement C D X} {Q : Placement C D Y} {A : Audience α D}
  {R : Placement α D X} {T : Placement α D Y} {L}

theorem Ready.turn (h : L.Ready (allowed P S A R))
    (hf : ∀ j, F j = mirror e (E j)) (he : Placement.Order P.dual Q e)
    (ha : A.DualAt R T e) :
    (L.turn hf).Ready (allowed Q S A T) := by
  intro i
  change L.I at i
  erw [L.gate_turn]
  refine ⟨?_,ha.two (h i).2⟩
  have hg := allows_dual (h i).1
  rw [Physical.dual_pair] at hg
  exact (he.inverse.parallel he.inverse).move hg

theorem Minimal.turn (h : L.Minimal (allowed P S A R))
    (hf : ∀ j, F j = mirror e (E j)) (he : Placement.Order P.dual Q e)
    (ha : A.DualAt R T e) (hb : A.DualAt T R e.symm) :
    (L.turn hf).Minimal (allowed Q S A T) := by
  refine ⟨h.1.turn hf he ha,fun M hM => ?_⟩
  have hs := dual_order he.inverse
  rw [double_dual] at hs
  have hg (j : J) : E j = mirror e.symm (F j) := by rw [hf,mirror_back]
  exact h.2 _ (hM.turn hg hs hb)

end Slot.Grid

end Holant.Pauli

