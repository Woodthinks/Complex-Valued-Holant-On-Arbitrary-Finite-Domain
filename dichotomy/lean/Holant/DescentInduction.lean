import Holant.DescentStep
import Holant.DescentSize

/-!
# Induction on the occupied edge coordinates

The geometric input to the induction is a local chart for each member of
a family of integral arrays. A chart gives a weight law and a normalized
model before the prices are computed. Its closure requirement concerns
only the simultaneous coordinate projections after a zero-level move.
The conclusion identifies the algorithm's given closed orbit with a
normalized model, over the very same residue field extension.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]
open Channel.Filtration Physical Weight
variable {C W D : Type} {I A : W → Type}

open Regular
variable (v : Place k) (p : ℕ) (pin : (Σ u,I u) ≃ C × Bool)
    [Fintype W] [Fintype C] [Fintype D] [∀ u, Fintype (I u)]
    [DecidableEq C] [DecidableEq D] [∀ u, DecidableEq (I u)]
    (family : Input v.A D I → Prop) (normal : Input k D I → Prop)

structure Chart (X : Input v.A D I) where
  A : W → Type
  [fin : ∀ u, Fintype (A u)]
  label : ∀ u, I u → A u → D
  ℓ : C → D → D
  f : Input ℂ D I
  g : Input v.A D I
  L : C → Submodule ℚ (D → ℚ)
  V : ∀ u, Submodule ℝ (A u → ℝ)
  s : (Σ u,A u) → ℚ
  prob : (Σ u,A u) → ℝ
  n : ℕ
  coprime : n.Coprime p
  specializes : Packed.Specializes (pack pin (complexify v X)) (pack pin f)
  occupied : size pin f ≤ size pin X
  model : Model v p ⟨pin,label⟩ ℓ s f g
  law : Pattern.Law ⟨pin,label⟩ L V prob
  stable : Pattern.Stable ⟨pin,label⟩ V prob
  cost : Weight.lift s ∈ Pattern.variations V
  cover : Covered pin ℓ f n
  tested : Tested pin ℓ (reduce v g) n
  splits : Split pin ℓ (reduce v g) n
  output : normal (reduce v g)
  project : ∀ H : Pattern.Selection ⟨pin,label⟩ L s, H.level = 0 →
    family (face ℓ H g)

attribute [instance] Chart.fin

variable {v p pin family normal} [IsAlgClosed k] [CharP k p] [Nonempty W]

set_option maxHeartbeats 700000 in
theorem descend {Z : Packed.Tensor k C D} (hp : p.Prime)
    (local_chart : ∀ X, family X → Fibre v (bundle v pin X) Z →
      Nonempty (Chart v p pin family normal X))
    (X : Input v.A D I) (hX : family X) (h : Fibre v (bundle v pin X) Z) :
    ∃ g, normal g ∧ Packed.Orbit Z (pack pin g) := by
  revert hX h
  refine (measure (size (B := v.A) pin)).wf.induction (C := fun U =>
    family U → Fibre v (bundle v pin U) Z → ∃ g, normal g ∧ Packed.Orbit Z (pack pin g)) X ?_
  intro Y ih hX h
  obtain ⟨a⟩ := local_chart Y hX h
  obtain ⟨H⟩ := a.law.delete a.stable a.cost
  have he : Packed.Specializes (v.A.subtype ∘ bundle v pin Y) (pack pin a.f) := by
    rw [bundle_generic]
    exact a.specializes
  obtain ⟨hz,hy⟩ := a.model.advance H hp h he a.cover a.tested
  let P : Pattern C D I a.A := ⟨pin,a.label⟩
  by_cases ha : ∀ u x, keep H u (P.tuple u x)
  · exact ⟨_,a.output,a.model.finish H a.coprime hy a.cover a.tested a.splits ha⟩
  have hd : size pin (face a.ℓ H a.g) < size pin Y :=
    lt_of_lt_of_le (a.model.decrease H ha) a.occupied
  exact ih (face a.ℓ H a.g) hd (a.project H hz) hy

end Holant.Descent
