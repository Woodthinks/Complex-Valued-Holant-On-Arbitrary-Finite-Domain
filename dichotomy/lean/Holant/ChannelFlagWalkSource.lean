import Holant.ChannelFlagWalkSlot
import Holant.ChannelFlagWalkSeed

/-! Reading every slot of a nonzero row as a named physical site. The
normalization used in the survey may differ from any previous scan. -/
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

namespace Plan.Viewed
open Slot.Array
open Channel.Filtration.Physical (Site Input)
open Link
variable {P : Plan pin A F} (B : P.Viewed)
variable (H : Holant.Pauli.Physical S)


variable {x y z : W.Point} {T : Matrix (SpaceAt x) (SpaceAt y) ℂ}

open Holant.Channel.Filtration.Physical (combined)
open Change.CutProfile

namespace Source
variable {B} {f g : Input ℂ D I} (d : B.Source f g)
  (v : V) (p : Branch F f v) (i : W.Positions v)


abbrev forms := Channel.Filtration.Physical.combined pin (formats P d.physical) d.surveys
abbrev marksAt (i : W.Positions v) := (d.region v p).label i.1 ((B.rename ⟨v,i.1⟩).axis i.2)
abbrev spot (p : Branch F f v) (i : W.Positions v) := W.point v p.val.1 i
abbrev siteAt := B.address d.physical (spot v p i) (d.marksAt v p i)
abbrev tether := Link.Tether (Link.Form.Occurs d.forms) (Link.Form.Seeds d.forms)
abbrev tethered (x : W.Point) := ∀ l,Nonempty
    (Channel.Filtration.Physical.Carrier (formats P d.physical) (B.address d.physical x l)) →
    d.tether (B.address d.physical x l)

theorem marks_at : d.marksAt v p i = tag A (spot v p i) (p.val.2 i) := by
  have h := (B.rename ⟨v,i.1⟩).axis.symm_apply_apply i.2
  exact congrArg (fun j => marks A v p.val.1 p.val.2 ⟨i.1,j⟩) h

theorem inhabited : Nonempty (Channel.Filtration.Physical.Carrier
    (formats P d.physical) (d.siteAt v p i)) :=
  ⟨B.witness d.physical v p.val.1 p.val.2 i⟩

theorem single (q : (d.profile v p).U) : d.tether (d.siteAt v p q.val) :=
  .base ⟨⟨v,p⟩,q,rfl⟩

theorem double (q : (d.profile v p).L) :
    d.tether (d.siteAt v p ((d.profile v p).first q)) ↔
    d.tether (d.siteAt v p ((d.profile v p).last q)) :=
  ⟨.arrive (Link.Form.Occurs.pair (A := d.forms) ⟨v,p⟩ q),.depart (Link.Form.Occurs.pair (A := d.forms) ⟨v,p⟩ q)⟩

theorem index_label (x : W.Point) (l : D)
    (u : Channel.Filtration.Physical.Carrier (formats P d.physical) (B.address d.physical x l)) :
    tag A x (B.index d.physical x l u) = l := by
  have h := (B.rename x.1).labels x.2.1 x.2.2 (B.index d.physical x l u)
  refine h.symm.trans (Eq.trans ?_ u.property)
  exact congrArg ((A (headAt pin (pin x.1).1)).mark _ _)
    (((B.rename x.1).cell x.2.1 x.2.2).apply_symm_apply u.val)

theorem attach (hh : W.hit f (spot v p i)) (ht : d.tether (d.siteAt v p i)) :
    d.tethered (spot v p i) := by
  rintro l ⟨u⟩
  have he : d.marksAt v p i = l :=
    (d.marks_at v p i).trans ((retained_constant d.physical d.available A v p.val.1 i
      ((W.retained_iff f v p.val.1 i).mpr hh) (p.val.2 i)
      (B.index d.physical (spot v p i) l u)).trans (d.index_label _ l u))
  rw [← he]
  exact ht

end Source

end Plan.Viewed
end Holant.Pauli.Sites.Selection
