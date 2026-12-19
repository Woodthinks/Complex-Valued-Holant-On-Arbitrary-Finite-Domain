import Holant.ChannelFlagBooksMeasured
import Holant.ChannelFlagBooksQuarter
import Holant.ChannelFlagBooksPolar

/-! A single phase times a bounded list of entries on each sector. The
list depends on dimensions and the three finite input lists only. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)
variable {Z : Set ℂ} {n : ℕ} (w t z : ∀ v,Directions (r.localDirections v))
  (v : V) (a : W.LabelsAt v)
  (H : Holant.Pauli.Physical S)

namespace Plan.Viewed
variable {P : Plan pin A F} (B : P.Viewed)
variable (h : Aligned N.sides pin)
  (hf : N.Prepared (fun v => r.expanded (w v)) n Z)
  (hw : ∀ v,r.fitted (w v))
  (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z)
  (h₁ : Selected K F (r.updated (fun v => r.adjust (w v) (z v)) t) J)
  (h₂ : W.CompleteAt (r.updated (fun v => r.adjust (w v) (z v)) t))


def sectorList (M J : FiniteForm.Menu) (Z : Set ℂ) (n : ℕ) :=
  Modulus.templates (projectiveList M J n).values (quarterList Z n) (massList Z n) n

theorem finite_sectorList (M J : FiniteForm.Menu) (hz : Z.Finite) (n : ℕ) :
    (sectorList M J Z n).Finite :=
  Modulus.finite (projectiveList M J n).finite (finite_quarters hz n) (mass_finite hz n) n

omit [DecidableEq D] in
theorem ket_ne (h : W.ketAt f v a ≠ 0) : ket F f v a ≠ 0 := by
  have hu := kron_iso (fun i => (rowFrame F v a i).val)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (rowFrame F v a i).property)
  exact fun e => h (by
    have he := congrArg ((CutProfile.productFrame (rowFrame F v a))ᴴ *ᵥ ·) e
    rw [ket,Matrix.mulVec_mulVec,hu,Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact he)

include H B h hf hw hz h₁ h₂ in
theorem scalar (hn : W.ketAt (r.updated (fun v => r.adjust (w v) (z v)) t) v a ≠ 0) :
    ∃ (κ : ℂ) (g : Config (W.Row v a) → ℂ),star κ * κ = 1 ∧
      (∀ x,ket F (r.updated (fun v => r.adjust (w v) (z v)) t) v a x = κ * g x) ∧
      ∀ x,g x ∈ sectorList M J Z n := by
  have h₀ := ket_ne (F:=F) v a hn
  have hp := twisted_at w t (fun u => r.adjust (w u) (z u)) H hf
  obtain ⟨b,hb,hg⟩ := h₁.nonzero H hp v a h₂ h₀
  obtain ⟨q,hq,hn',hr⟩ := B.row_multiple w t z v a h hz (hf.arity v)
  have hc := (Fintype.card_le_of_injective (B.word v a) (B.word v a).injective).trans (hf.volume v)
  exact Modulus.normalize hb hg hq hn' hr h₀ (fitted_mass w t v a H hf (hw v)) hc

end Plan.Viewed
end Holant.Pauli.Sites.Selection
