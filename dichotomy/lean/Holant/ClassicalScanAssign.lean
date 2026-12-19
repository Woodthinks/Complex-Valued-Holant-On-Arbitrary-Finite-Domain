import Holant.ClassicalScanNumber

/-!
# A scan update preserving all other physical edges
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites

open Conditional Replay Slot

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v} {A : Audience α D} {R : ∀ p, Placement α D (B p)}
  {t : N.Sources}

namespace Scan

variable {W : N.Scan} {n : ℕ} {Z : Set ℂ} [∀ p, DecidableEq (B p)]
  {f : ∀ v, Change.Config (Local I B v) → ℂ}

omit [∀ p, DecidableEq (B p)] in
theorem on_source (h : W.selection.Scanned A R)
    (ha : A.DualAt (R t.val) (R (N.σ t.val)) (N.e t.val))
    {U : N.Numbered t.val} (hu : U.U.Screened A R) :
    ∃ W' : N.Scan, W'.selection.Scanned A R ∧ W'.slot t.val = U ∧
      ∀ q, q ≠ t.val → q ≠ N.σ t.val → W'.slot q = W.slot q := by
  let L := Function.update (Function.update W.slot t.val U) (N.σ t.val) (U.reverse (t := t))
  have lt : L t.val = U := by
    simp only [L,Function.update_of_ne (N.free t.val).symm,Function.update_self]
  have lr : L (N.σ t.val) = U.reverse (t := t) := Function.update_self _ _ _
  have rest (q) (hs : q ≠ t.val) (ht : q ≠ N.σ t.val) : L q = W.slot q := by
    simp only [L,Function.update_of_ne hs,Function.update_of_ne ht]
  have dual (u : N.Sources) : L (N.σ u.val) = (L u.val).reverse (t := u) := by
    by_cases e : u = t
    · subst u; rw [lt,lr]
    have ne : u.val ≠ t.val := fun he => e (Subtype.ext he)
    have hs (a b : N.Sources) : a.val ≠ N.σ b.val := by
      intro he
      exact (N.opposite _).mp (he ▸ a.property) b.property
    rw [rest _ (hs t u).symm (N.σ.injective.ne ne),rest _ ne (hs u t),W.dual]
  refine ⟨⟨L,dual⟩,?_,lt,rest⟩
  intro q
  change (L q).U.Screened A R
  by_cases ht : q = t.val
  · subst q; rw [lt]; exact hu
  by_cases hr : q = N.σ t.val
  · subst q; rw [lr]; exact hu.reverse ha
  rw [rest _ ht hr]
  exact h q

theorem replace (h : W.selection.Scanned A R) (ha : N.Observes f n Z A R)
    (p : Σ v, I v) (K : N.Numbered p) (hK : K.U.Screened A R) :
    ∃ W' : N.Scan, W'.selection.Scanned A R ∧ W'.slot p = K ∧
      ∀ q, q ≠ p → q ≠ N.σ p → W'.slot q = W.slot q := by
  obtain ⟨u,rfl⟩ := N.sides.surjective p
  cases u with
  | inl t => exact on_source h (ha.along t) (U := K) hK
  | inr t =>
    change N.Numbered (N.σ t.val) at K
    have hb : K.U.Screened A R := hK
    obtain ⟨U,hu,he⟩ := K.back hb (ha.back t)
    obtain ⟨W',hw',hu',hr⟩ := on_source h (ha.along t) (U := U) hu
    refine ⟨W',hw',?_,?_⟩
    · change W'.slot (N.σ t.val) = K
      rw [W'.dual,hu',he]
    intro q h1 h2
    change q ≠ N.σ (N.σ t.val) at h2
    rw [N.invol] at h2
    exact hr q h2 h1

end Scan
end Sites

end Holant.Pauli

