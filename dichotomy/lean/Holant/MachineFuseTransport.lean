import Holant.MachineFuseReach

/-! A finite propagation closure is unchanged by an injective numbering
whose extra points have no incoming edges or initial marks. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Propagation
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]
  (number : A ↪ B) (seedA : A → Prop) (stepA : A → A → Prop)
  (seedB : B → Prop) (stepB : B → B → Prop)

theorem closure_numbered
    (start : ∀ a,seedB (number a) ↔ seedA a)
    (edge : ∀ a b,stepB (number a) (number b) ↔ stepA a b)
    (startRange : ∀ b,seedB b → b ∈ Set.range number)
    (targetRange : ∀ b c,stepB b c → c ∈ Set.range number) (a : A) :
    closure seedB stepB (number a) ↔ closure seedA stepA a := by
  constructor
  · intro h
    let target (b : B) := ∃ a,b = number a ∧ closure seedA stepA a
    have closedTarget : Closed seedB stepB target := by
      constructor
      · intro b hb
        obtain ⟨a,rfl⟩ := startRange b hb
        exact ⟨a,rfl,(closed seedA stepA).1 a ((start a).mp hb)⟩
      · intro b c ht hbc
        obtain ⟨a,rfl,ha⟩ := ht
        obtain ⟨k,rfl⟩ := targetRange (number a) c hbc
        exact ⟨k,rfl,(closed seedA stepA).2 a k ha ((edge a k).mp hbc)⟩
    obtain ⟨k,eq,hk⟩ := (universal seedB stepB (number a)).mp h target closedTarget
    have same : k = a := number.injective eq.symm
    rwa [same] at hk
  · intro h
    let target (a : A) := closure seedB stepB (number a)
    have closedTarget : Closed seedA stepA target := by
      constructor
      · intro a ha
        exact (closed seedB stepB).1 _ ((start a).mpr ha)
      · intro a b ha hab
        exact (closed seedB stepB).2 _ _ ha ((edge a b).mpr hab)
    exact (universal seedA stepA a).mp h target closedTarget

end Holant.Oracle.Propagation
