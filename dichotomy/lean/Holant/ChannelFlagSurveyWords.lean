import Holant.ChannelFlagSurveyKets
import Holant.ChannelFlagSurveyTiles

/-! Identification of every row in a fine tuple with its tensor coordinate. -/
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
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
variable {P : Plan pin A F} (B : P.Viewed)

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} (H : Holant.Pauli.Physical S)
    (avail : ∀ v,Available (N.P v) S (f v))
    (complete : W.CompleteAt f) (normal : W.Normalized f A F)
    (v : V) (a : W.LabelsAt v)

open Holant.Channel.Filtration.Physical (Tile Survey)
open Change.CutProfile
variable (x : Config (W.Row v a))


abbrev marks (A : W.Diagonal r) (v : V) (a : W.LabelsAt v) (x : Config (W.Row v a))
    (i : W.Positions v) := Mark A v a i (x i)

abbrev chart := B.fine H v a (marks A v a x)
abbrev fields := B.axis H v a (marks A v a x)
abbrev viewAt (i : W.Positions v) := (B.cell H v a (marks A v a x) i).symm

abbrev witness (i : W.Positions v) :=
  (B.cell H v a (marks A v a x) i) ⟨x i,rfl⟩

theorem witness_back :
    embed (B.viewAt H v a x) (B.witness H v a x) = x := by
  funext i
  exact congrArg Subtype.val ((B.cell H v a (marks A v a x) i).symm_apply_apply ⟨x i,rfl⟩)

theorem embedded (y : (B.chart H v a x).Word) :
    (B.chart H v a x).row y =
      B.word v a (embed (B.viewAt H v a x) (fun i => y (B.fields H v a x i))) := by
  obtain ⟨z,rfl⟩ := (B.rows H v a (marks A v a x)).surjective y
  rw [show (B.chart H v a x).row _ = _ from B.row_eq H v a (marks A v a x) z]
  apply congrArg (B.word v a)
  funext i
  have he := B.rows_cell H v a (marks A v a x) z i
  exact congrArg Subtype.val (((B.cell H v a (marks A v a x) i).eq_symm_apply).mpr he.symm)

theorem represented_at (g : (I v → D) → ℂ) (h : Spin.M B.U v *ᵥ f v = g)
    (y : (B.chart H v a x).Word) :
    g ((B.chart H v a x).row y) =
      ket F f v a (embed (B.viewAt H v a x) (fun i => y (B.fields H v a x i))) := by
  rw [← h,B.embedded H v a x y,B.word_entry]

theorem contains_word :
    B.word v a x ∈ Set.range (B.chart H v a x).row :=
  ⟨B.rows H v a (marks A v a x) (fun i => ⟨x i,rfl⟩),B.row_eq H v a (marks A v a x) _⟩

end Plan.Viewed
end Holant.Pauli.Sites.Selection
