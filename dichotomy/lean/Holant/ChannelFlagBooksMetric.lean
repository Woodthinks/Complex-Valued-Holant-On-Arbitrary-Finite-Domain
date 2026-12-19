import Holant.ChannelFlagBooksForm
import Holant.ClassicalMassList

/-! The squared norm of a measured ket is independent of the physical frames. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical ComplexOrder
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

open Plan.Viewed
variable {Z : Set ℂ} {n : ℕ} (h : Selected K F f J)
  (H : Holant.Pauli.Physical S) (hf : N.Prepared f n Z) (v : V) (a : W.LabelsAt v)
  {c : ℂ} {hr : Ready (c • W.ketAt f v a)} (Q : hr.Family)
  {z : Config (W.Row v a)} (hz : (c • W.ketAt f v a) z ≠ 0)


def magnitude {X : Type} [Fintype X] (u : X → ℂ) := u ⬝ᵥ star u

theorem magnitude_iso {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (A : Matrix Y X ℂ) (h : Aᴴ * A = 1) (u : X → ℂ) :
    magnitude (A *ᵥ u) = magnitude u := by
  unfold magnitude
  rw [dotProduct_comm,dotProduct_comm u,Matrix.star_mulVec,← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem magnitude_ne {X : Type} [Fintype X] {u : X → ℂ} (hn : u ≠ 0) :
    magnitude u ≠ 0 := by
  rw [magnitude,dotProduct_comm]
  exact mt dotProduct_star_self_eq_zero.mp hn

omit [DecidableEq D] in
theorem ket_magnitude :
    magnitude (Plan.Viewed.ket F f v a) =
      magnitude (Conditional.project (W.E v) (f v) a) := by
  have hu := kron_iso (fun i => (rowFrame F v a i).val)
    (fun i => Matrix.mem_unitaryGroup_iff'.mp (rowFrame F v a i).property)
  have hg := (Slot.Array.grid (W.grids v)).iso a
  exact (magnitude_iso _ hu (W.ketAt f v a)).trans
    ((magnitude_iso _ hg (W.ketAt f v a)).symm.trans
      (congrArg magnitude (Slot.Array.restore (W.grids v) _ _)))

def massList (Z : Set ℂ) (n : ℕ) := insert (1 : ℂ) (Mass.chain n Z n)

theorem mass_finite (h : Z.Finite) (n : ℕ) : (massList Z n).Finite :=
  (Mass.chain_finite h n n).insert _

theorem measured_mass (H : Holant.Pauli.Physical S)
    (hf : N.Prepared f n Z) (hn : NormOne (f v)) :
    magnitude (Plan.Viewed.ket F f v a) ∈ massList Z n := by
  rw [ket_magnitude]
  rcases isEmpty_or_nonempty (I v) with hi|hini
  · have e : Conditional.family (W.E v) a = 1 := by
      let _ := hi
      have h : (fun i => W.E v i (a i)) = fun i => (1 : Op (Holant.Pauli.Local I (fun _ => D) v i)) :=
        funext fun i => isEmptyElim i
      exact (congrArg kron h).trans kron_one
    rw [Conditional.project,e,Matrix.one_mulVec]
    exact Or.inl hn
  obtain ⟨i⟩ := hini
  have he (j : I v) : Sectors (W.E v j) := (W.item ⟨v,j⟩).panel.sectors
  have hs (j : I v) : SupportOf (reduced (f v) (Change.Bundle.one
      (Holant.Pauli.Local I (fun _ => D) v) j)) (∑ s, W.E v j s) :=
    (W.item ⟨v,j⟩).panel.total.symm ▸ hf.supports v j
  have hb := (family_sectors he).bound.trans (hf.volume v)
  have hm := Mass.all_masses H he (fun j => (W.item ⟨v,j⟩).panel.gate)
    hs (hf.available v) (hf.spectra v) (fun j => hf.width ⟨v,j⟩) hb i univ a
  rw [Mass.mass_all he a i,← Mass.mass_total] at hm
  have hle : (univ : Finset (I v)).card ≤ n := by simpa using hf.arity v
  exact Or.inr (Mass.chain_mono n Z hle hm)

end Holant.Pauli.Sites.Selection
