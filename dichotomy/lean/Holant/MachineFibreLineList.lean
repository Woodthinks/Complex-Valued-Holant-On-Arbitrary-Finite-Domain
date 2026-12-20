import Holant.MachineFibreLineFrame

/-! A point is indexed by all physical packet lines, independently
of the order of its recovered numerical entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle Chart Chart.Transfer Pauli.Route
open scoped Classical

variable {D K L I J : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {φ : K →+* L} {s t : SpinFrame D L} {p q : Bool}
  {P Q : Relay.Label D ℂ → Prop} {A : I → Relay.Label D K → Prop}
  {B : J → Relay.Label D K → Prop}

def LineList (ν : Descent.Place L) (φ : K →+* L) (s : SpinFrame D L)
    (p : Bool) (P : Relay.Label D ℂ → Prop) (A : I → Relay.Label D K → Prop) : Prop :=
  (∀ i,∃ X,P X ∧ ∀ M,A i M ↔ LineFrame ν φ s X (lineSide p M)) ∧
    ∀ X,P X → ∃ i,∀ M,A i M ↔ LineFrame ν φ s X (lineSide p M)

theorem dual_twice (s : SpinFrame D L) : s.dual.dual = s := rfl

omit [Fintype D] [DecidableEq D] [Field K] in
theorem lineSide_flip (p : Bool) (M : Relay.Label D K) :
    lineSide (!p) M = lineSide true (lineSide p M) := by cases p <;> rfl

theorem LineList.dual (h : LineList ν φ s p P A)
    (flip : ∀ X,Q (lineSide true X) ↔ P X) : LineList ν φ s.dual (!p) Q A := by
  have pass (X : Relay.Label D ℂ) (M : Relay.Label D K) :
      LineFrame ν φ s X (lineSide p M) ↔
        LineFrame ν φ s.dual (lineSide true X) (lineSide (!p) M) := by
    rw [lineSide_flip]
    exact ⟨fun a => a.dual,fun a => a.dual⟩
  constructor
  · intro i
    obtain ⟨X,u,v⟩ := h.1 i
    exact ⟨_,(flip X).mpr u,fun M => (v M).trans (pass X M)⟩
  · intro X g
    obtain ⟨i,read⟩ := h.2 _ ((flip (lineSide true X)).mp g)
    exact ⟨i,fun M => (read M).trans (pass _ M)⟩

theorem LineList.frame (h : LineList ν φ s p P A)
    (same : ∀ X,P X → ∀ M,LineFrame ν φ t X M ↔ LineFrame ν φ s X M) :
    LineList ν φ t p P A := by
  constructor
  · intro i
    obtain ⟨X,u,v⟩ := h.1 i
    exact ⟨X,u,fun M => (v M).trans (same X u _).symm⟩
  · intro X u
    obtain ⟨i,v⟩ := h.2 X u
    exact ⟨i,fun M => (v M).trans (same X u _).symm⟩

theorem LineList.transport (h : LineList ν φ s p P A) (g : LineList ν φ t q Q B)
    {n : ℕ} (e : Fin n ≃ D × D) (U : Box n K) (T : MapOn (D × D) ℂ)
    (read : (Comparison.ofSpinFrames e ν.A.subtype ν.reduce φ Subtype.val_injective).reads s t
      (T.submatrix (e.prodCongr e) (e.prodCongr e)) U)
    (out : ∀ X,P X → Q (linePush T X))
    (back : ∀ Y,Q Y → ∃ X,P X ∧ linePush T X = Y) :
    (∀ i,∃ j,∀ M,A i M → B j (lineAction e p q U M)) ∧
      (∀ j,∃ i,∀ M,A i M → B j (lineAction e p q U M)) := by
  have act (X) (M) (r : LineFrame ν φ s X (lineSide p M)) :
      LineFrame ν φ t (linePush T X) (lineSide q (lineAction e p q U M)) := by
    have z := LineFrame.move e U T read r
    rw [linePush_numbered] at z
    cases q <;> exact z
  constructor
  · intro i
    obtain ⟨X,hX,z⟩ := h.1 i
    obtain ⟨j,y⟩ := g.2 _ (out X hX)
    exact ⟨j,fun M r => (y _).mpr (act X M ((z M).mp r))⟩
  · intro j
    obtain ⟨Y,hY,y⟩ := g.1 j
    obtain ⟨X,hX,rfl⟩ := back Y hY
    obtain ⟨i,z⟩ := h.2 _ hX
    exact ⟨i,fun M r => (y _).mpr (act X M ((z M).mp r))⟩

end Holant.Oracle.Transfer
