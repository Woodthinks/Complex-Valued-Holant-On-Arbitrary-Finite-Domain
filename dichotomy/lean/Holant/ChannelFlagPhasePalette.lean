import Holant.ScalarPhases
import Mathlib.Data.Finset.NAry

/-! Convert the local character output on occupied classical sectors
into the coefficient palette required by the integral chart. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Local
open PhaseFlow
open scoped Classical

variable {k I D T : Type} [Field k] [Fintype I] [Fintype D] [DecidableEq D]
  [Fintype T] {v : Descent.Place k} {J : I → Type} [∀ i, Fintype (J i)]
  {p : I → D → D} {f : Data ℂ I D}

def coefficientPalette (phases entries : Finset ℂ) : Finset ℂ :=
  insert 0 (Finset.image₂ (· * ·) phases entries)

omit [Fintype D] [Fintype T] [∀ i, Fintype (J i)] in
/-- One phase per occupied classical sector acts uniformly on all its
entries. The same incidence corrections work on every weight part. -/
theorem UnitPalette.of_characters {phases entries : Finset ℂ}
    {a : ∀ i, T → J i} (label : ∀ i, D → J i) {lam : T → PhaseFlow.Unit v}
    (h : PhaseFlow.Local.Listed (phases : Set ℂ) a lam)
    (hf : ∀ x, f x ≠ 0 →
      ∃ t w, w ∈ entries ∧ (∀ i, label i (x i) = a i t) ∧ f x = (lam t).read * w) :
    UnitPalette v (coefficientPalette phases entries) p f := by
  obtain ⟨c,u,hu⟩ := h
  intro t
  refine ⟨c.read, fun i j => (u i (label i j)).read, c.phase,
    fun i j => (u i (label i j)).phase, fun x => ?_⟩
  by_cases hx : labels p x = t
  · by_cases hz : f x = 0
    · simp [part, hx, hz, coefficientPalette]
    · obtain ⟨j,w,hw,hl,he⟩ := hf x hz
      have ha : c.read * (∏ i, (u i (label i (x i))).read) * (lam j).read ∈ phases := by
        simpa only [hl, Finset.mem_coe] using hu j
      have hb := Finset.mem_image₂_of_mem (f := (· * ·)) ha hw
      apply Finset.mem_insert_of_mem
      simpa only [part, hx, ite_true, phaseProduct, he, mul_assoc] using hb
  · simp [part, hx, coefficientPalette]

end Holant.Channel.Filtration.Local
