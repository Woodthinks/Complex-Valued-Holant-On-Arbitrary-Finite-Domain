import Framework.PackedInput
import Framework.Unpacking

/-! Packed source vertices and ordered three-position splitters form one finite alphabet of arity at most r. The menu handles arbitrary diagrams in both directions. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing


variable {D : Type} {m r : ℕ} (F : Alphabet D)
abbrev Recipes := (i : F.Label) → Division m (F.degree i) r

def boxes (s : Recipes (m := m) (r := r) F) : F.Label ⊕ Step m → Box F m
  | .inl i => source F i (s i)
  | .inr j => gate3 j F

variable (s : Recipes (m := m) (r := r) F)

theorem small_boxes (a : 0<m) (i) : (boxes F s i).vertices ≤ m := by
  cases i with
  | inl => exact a
  | inr j => exact j.property

theorem bounded_boxes (h : 3≤r) (i) : (boxes F s i).arity ≤ r := by
  cases i with
  | inl j => exact source_size F _ (s j)
  | inr j =>
    change Fintype.card (Unit ⊕ Unit ⊕ Unit) ≤ r
    simpa [Fintype.card_sum] using h

variable [DecidableEq D]

abbrev wordMenu := alphabet (boxes F s)

theorem width (h : 3≤r) : FixedLift.small (wordMenu F s) r :=
  bounded _ (by omega) (bounded_boxes F s h)

variable [Fintype D] (a : 0<m)

theorem supplies : Supplies F (wordMenu F s) :=
  fun j => gate (boxes F s) (.inr j)

theorem models : Substitution.Simulates F (wordMenu F s) (single D a) :=
  fun i => input F i (s i) (wordMenu F s) a (supplies F s) (gate (boxes F s) (.inl i))

include a in
theorem composition :
    (∃ N : ℕ, ∀ G : Instance F, ∃ H : Instance (wordMenu F s), H.size ≤ N*G.size ∧
       Holant.partition H=Holant.partition G) ∧
    (∀ G : Instance (wordMenu F s), Holant.partition G=0 ∨ ∃ (H : Instance F) (n : ℕ),
      H.size ≤ m*G.size ∧ n ≤ G.edges ∧
        Holant.partition G=(Fintype.card (Word D m) : ℂ)^n * Holant.partition H) :=
  ⟨Substitution.linear F _ _ (models F s a),backward (boxes F s) (small_boxes F s a)⟩

end Holant.Framework.Packing
