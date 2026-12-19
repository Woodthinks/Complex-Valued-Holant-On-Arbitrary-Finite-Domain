import Holant.ClassicalPeriodHistogram

/-!
# A finite displayed family of return choices

All nonzero entries of the display are actual transfers. Zero
entries represent rejected choices. The endpoint assignment remains
total, so that a product can be indexed by independent histories.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D I J A : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  [Fintype I] [Fintype J] [Fintype A]
  {U : Placement α D X} {P : J → Op X} {r : J → J → Map X X → Prop}


structure Rows (S : Set (Gate G D)) (U : Placement α D X) (P : J → Op X)
    (r : J → J → Map X X → Prop) where
  labels : Type
  space : Type
  [fin : Fintype labels]
  [dec : DecidableEq labels]
  [finite : Fintype space]
  [eq : DecidableEq space]
  W : Placement α D space
  E : labels → Op space
  code : Code S W E
  maps : labels → Map X X
  physical : Available S W E U.dual U maps
  a : labels → J
  b : labels → J
  transfer : ∀ {x y A}, r x y A → ∃ M p, Step (P x) (P y) M A p
  source : ∀ i, maps i ≠ 0 → r (a i) (b i) (maps i)
  onto : ∀ {x y A}, r x y A → ∃ i, a i = x ∧ b i = y ∧ maps i = A

attribute [instance] Rows.fin Rows.dec Rows.finite Rows.eq

namespace Rows

variable (L : Rows S U P r)

def weights (i : L.labels) : ℂ :=
  if L.maps i = 0 then 0 else (L.E i).trace * ((P (L.a i)).trace * (P (L.b i)).trace⁻¹)

omit [DecidableEq X] [DecidableEq D] [Nonempty D] [Fintype J] in
theorem live (h : Sectors P) (i : L.labels) :
    0 ≤ L.weights i ∧ (L.weights i ≠ 0 ↔ L.maps i ≠ 0) := by
  have ht := mul_pos (L.code.sectors.strict i)
    (mul_pos (h.strict (L.a i)) (inv_pos.mpr (h.strict (L.b i))))
  rw [weights]
  split
  · next he => simp [he]
  next he => exact ⟨ht.le,iff_of_true ht.ne' he⟩

omit [DecidableEq X] [DecidableEq D] [Nonempty D] [Fintype J] in
theorem pullback (i : L.labels) :
    (L.E i).trace • (right (fold (L.maps i)) ⊗ₖ left (fold (L.maps i))) =
      L.weights i • (P (L.a i) ⊗ₖ (P (L.b i))ᵀ) := by
  rw [weights]
  split
  · next h =>
      have hh : right (fold (0 : Map X X)) = 0 := by ext; simp [right,fold]
      rw [h,hh,Matrix.zero_kronecker,smul_zero,zero_smul]
  next h =>
    obtain ⟨M,p,hM⟩ := L.transfer (L.source i h)
    rw [folded_start hM,folded_finish hM,Matrix.kronecker_smul,smul_smul]

omit [DecidableEq X] [DecidableEq D] [Nonempty D] [Fintype J] in
theorem realizes [DecidableEq J] (h : Sectors P) (x y : J) :
    scores L.a L.b L.weights x y ≠ 0 ↔ ∃ A, r x y A := by
  rw [score_iff (fun i => (L.live h i).1)]
  constructor
  · rintro ⟨i,rfl,rfl,hi⟩
    exact ⟨_,L.source i ((L.live h i).2.mp hi)⟩
  rintro ⟨A,ha⟩
  obtain ⟨i,rfl,rfl,rfl⟩ := L.onto ha
  obtain ⟨_,_,hm⟩ := L.transfer ha
  exact ⟨i,rfl,rfl,(L.live h i).2.mpr (map_live hm)⟩

include L in
theorem rectangle [DecidableEq J] (H : Physical S) (h : Sectors P) (x y u v : J)
    (hx : ∃ A, r x u A) (hy : ∃ A, r y u A) (hv : ∃ A, r y v A) : ∃ A, r x v A := by
  have ht := table_gate H L.code.sectors L.physical
  simp only [L.pullback] at ht
  rw [← L.realizes h] at hx hy hv ⊢
  exact score_rectangle h (fun i => (L.live h i).1) (H.positive _ _ ht) hx hy hv

end Rows

end Route

end Holant.Pauli

