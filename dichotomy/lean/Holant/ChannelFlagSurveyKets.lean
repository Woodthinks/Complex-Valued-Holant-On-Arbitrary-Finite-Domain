import Holant.ChannelFlagSurveySpots
import Holant.ChannelFlagRetainedInput

/-! Every occupied sector supplies a normalized cut profile. -/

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


abbrev Block := CutProfile (W.ketAt f v a) (rowFrame F v a) (Mark A v a)

abbrev ket (F : W.Slots) (f : Input ℂ D I) (v : V) (a : W.LabelsAt v) :=
  CutProfile.productFrame (rowFrame F v a) *ᵥ W.ketAt f v a

include H avail complete normal in
theorem block (x : Config (W.Row v a)) (hx : ket F f v a x ≠ 0) :
    Nonempty (Block (A:=A) (F:=F) (f:=f) v a) := by
  have hn : W.ketAt f v a ≠ 0 := by
    intro he
    exact hx (by rw [ket,he,Matrix.mulVec_zero];rfl)
  obtain ⟨c,_,hc⟩ := complete v
  let hr := hc a hn
  obtain ⟨z,hz⟩ := hr.anchor
  have hp (p : hr.Pairs) :
      W.Passage f (W.point v a p.val.1) (W.point v a p.val.2) (hr.factors p).W :=
    .pair v a (c a) hr _ _ p.property.1 (hr.factors p)
  exact ⟨⟨c a,hr,hr.factors,z,hz,
    W.free_uniform H v a (avail v) hr.factors hz,
    free_constant H avail A v a hr,
    fun p => (normal _ _ _ (hp p)).1,fun p => (normal _ _ _ (hp p)).2⟩⟩

end Plan.Viewed
end Holant.Pauli.Sites.Selection
