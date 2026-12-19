import Holant.ChannelFlagSurveyWords
import Holant.ChannelFlagSurveyReduction

/-! Occupied rows index a full two-sided survey, with provenance for every factor. -/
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


open Holant.Channel.Filtration.Physical (Tile Survey Surveys)
open Change.CutProfile

abbrev Branch (F : W.Slots) (f : Input ℂ D I) (v : V) :=
  {p : Σ a : W.LabelsAt v,Config (W.Row v a) // ket F f v p.1 p.2 ≠ 0}

structure Source (B : P.Viewed) (f g : Input ℂ D I) : Prop where
  physical : Holant.Pauli.Physical S
  available : ∀ v,Available (N.P v) S (f v)
  complete : W.CompleteAt f
  normal : W.Normalized f A F
  agrees : ∀ v,Spin.M B.U v *ᵥ f v = g v
  occupied : ∀ v y,g v y ≠ 0 → ∃ a x,B.word v a x = y

namespace Source
variable {B} {g : Input ℂ D I} (d : B.Source f g) (p : Branch F f v)

def profile (p : Branch F f v) : Block (f:=f) (F:=F) (A:=A) v p.val.1 :=
  Classical.choice (block d.physical d.available d.complete d.normal v _ _ p.property)

abbrev region (p : Branch F f v) := B.chart d.physical v p.val.1 p.val.2

theorem nonzero :
    (productFrame (rowFrame F v p.val.1) *ᵥ W.ketAt f v p.val.1)
      (embed (B.viewAt d.physical v p.val.1 p.val.2)
        (B.witness d.physical v p.val.1 p.val.2)) ≠ 0 := by
  rw [B.witness_back]
  exact p.property

def tile : Tile (d.region v p) ℂ :=
  (d.profile v p).tile (d.region v p) (B.fields d.physical v p.val.1 p.val.2)
    (B.viewAt d.physical v p.val.1 p.val.2) (B.witness d.physical v p.val.1 p.val.2)
    (d.nonzero v p)

theorem cohesive : (d.tile v p).cohesive :=
  (d.profile v p).cohesive (d.region v p) (B.fields d.physical v p.val.1 p.val.2)
    (B.viewAt d.physical v p.val.1 p.val.2) (B.witness d.physical v p.val.1 p.val.2)
    (d.nonzero v p)

theorem represents (s : I v → Bool) :
    (d.tile v p).Represents s (g v) (star (g v)) :=
  (d.profile v p).represents (d.region v p) (B.fields d.physical v p.val.1 p.val.2)
    (B.viewAt d.physical v p.val.1 p.val.2) (B.witness d.physical v p.val.1 p.val.2)
    (d.nonzero v p) s (g v) (B.represented_at d.physical v p.val.1 p.val.2 (g v) (d.agrees v))

def surveys : Surveys pin (fun c => (P.grids d.physical c).data) g (fun v => star (g v)) :=
  fun v => {
    T := Branch F f v
    fine := d.region v
    tile := d.tile v
    represents := fun p => d.represents v p _
    cover := by
      intro y hy
      obtain ⟨a,x,rfl⟩ := d.occupied v y hy
      rw [← d.agrees v,B.word_entry] at hy
      exact ⟨⟨⟨a,x⟩,hy⟩,B.contains_word d.physical v a x⟩
  }

theorem surveys_cohesive : Surveys.Cohesive d.surveys :=
  fun v p => d.cohesive v p

end Source
end Plan.Viewed
end Holant.Pauli.Sites.Selection
