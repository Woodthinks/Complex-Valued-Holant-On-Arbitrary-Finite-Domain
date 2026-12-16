import Holant.ShapePorts

/-! Tensor products by disjoint union, partial traces by changing a
boundary into internal slots, and products by a trace after a swap. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle
variable {C D W Z : Type} {A B H E F : Bundle C}

namespace Block

def side (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c)
    (q : ∀ c, Z × A.port c ≃ F.port c ⊕ H.port c) (c : C) :
    (W ⊕ Z) × A.port c ≃ (E.join F).port c ⊕ (B.join H).port c :=
  ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (p c) (q c))).trans
    (Equiv.sumSumSumComm _ _ _ _)

variable (p : ∀ c, W × A.port c ≃ E.port c ⊕ B.port c)
    (q : ∀ c, Z × A.port c ≃ F.port c ⊕ H.port c)

theorem side_left (z : State E D) (t : State F D) (x : State (B.join H) D) (w : W) :
    coordinates (side p q) (merge z t) x (.inl w) =
    coordinates p z (separate B H D x).1 w := by
  funext c i
  change Sum.elim (merge z t c) (x c)
    (Equiv.sumSumSumComm _ _ _ _ (.inl (p c (w,i)))) = Sum.elim _ _ (p c (w,i))
  cases p c (w,i) <;> rfl

theorem side_right (z : State E D) (t : State F D) (x : State (B.join H) D) (w : Z) :
    coordinates (side p q) (merge z t) x (.inr w) =
    coordinates q t (separate B H D x).2 w := by
  funext c i
  change Sum.elim (merge z t c) (x c)
    (Equiv.sumSumSumComm _ _ _ _ (.inr (q c (w,i)))) = Sum.elim _ _ (q c (w,i))
  cases q c (w,i) <;> rfl

def bend (p : ∀ c, W × A.port c ≃ E.port c ⊕ (B.join H).port c) (c : C) :
    W × A.port c ≃ (H.join E).port c ⊕ B.port c :=
  (p c).trans (((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
    (Equiv.sumAssoc _ _ _).symm).trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)))

theorem bend_apply (p : ∀ c, W × A.port c ≃ E.port c ⊕ (B.join H).port c)
    (z : State H D) (t : State E D) (x : State B D) (w : W) :
    coordinates (bend p) (merge z t) x w = coordinates p t (merge x z) w := by
  funext c i
  let e : E.port c ⊕ (B.join H).port c ≃ (H.join E).port c ⊕ B.port c :=
    (((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm).trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)))
  change Sum.elim (merge z t c) (x c) (e (p c (w,i))) = Sum.elim (t c) (merge x z c) (p c (w,i))
  rcases p c (w,i) with a|b|h <;> rfl

end Block

variable [Fintype C] [DecidableEq C] [Fintype D]
variable {S : Set (Gate A D)} {M : Gate B D} {N : Gate H D}

theorem Shape.together (h : Shape S B M) (g : Shape S H N) :
    Shape S (B.join H) (together M N) := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  obtain ⟨Z,hZ,F,L,hL,rfl⟩ := g
  let K : Block A (B.join H) (E.join F) (W ⊕ Z) (Gate A D) :=
    ⟨Sum.elim J.label L.label,Block.side J.entry L.entry,Block.side J.exit L.exit⟩
  refine ⟨_,inferInstance,_,K,?_,?_⟩
  · rintro (w|z)
    · exact hJ w
    · exact hL z
  ext x y
  simp only [K,Block.value,Bundle.together,Matrix.of_apply]
  rw [← (separate E F D).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Fintype.prod_sum_type,Finset.mul_sum,show ∀ a b, (separate E F D).symm (a,b) =
    merge a b from fun _ _ => rfl,Block.side_left,Block.side_right,Sum.elim_inl,Sum.elim_inr]

theorem Shape.close {M : Gate (B.join H) D} (h : Shape S (B.join H) M) :
    Shape S B (close H M) := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  let L : Block A B (H.join E) W (Gate A D) :=
    ⟨J.label,Block.bend J.entry,Block.bend J.exit⟩
  refine ⟨W,hW,_,L,hJ,?_⟩
  ext x y
  simp only [L,Block.value,Bundle.close,Matrix.of_apply]
  rw [← (separate H E D).symm.sum_comp,Fintype.sum_prod_type]
  simp only [show ∀ a b, (separate H E D).symm (a,b) = merge a b from fun _ _ => rfl,
    Block.bend_apply]

theorem Shape.mul {N : Gate B D} (h : Shape S B M) (g : Shape S B N) :
    Shape S B (M*N) := by
  rw [← close_mul]
  exact ((h.together g).relabel _ _).close

end Holant.Cook.Directed
