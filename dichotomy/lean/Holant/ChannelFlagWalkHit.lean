import Holant.ChannelFlagWalkFrame
import Holant.ChannelFlagWalkSource

/-! Every classical registration of an original position propagates to
all its occupied mark fibres, including the opposite incidence. -/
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

open Oracle.Propagation

theorem begin_at {a : W.LabelsAt v} {c : ℂ} (h : Ready (c • W.ketAt f v a))
    {j : W.Positions v} (hj : h.Free j) (hx : W.hit f (W.point v a j)) :
    d.tethered (W.point v a j) := by
  obtain ⟨x,hx'⟩ := h.turned_live (rowFrame F v a)
  let t : Branch F f v := ⟨⟨a,x⟩,hx'⟩
  obtain ⟨u,rfl⟩ := (d.profile v t).single_tip h hj
  exact d.attach v t _ hx (d.single v t u)

theorem along_pair {a : W.LabelsAt v} {c : ℂ} (h : Ready (c • W.ketAt f v a))
    {j k : W.Positions v} (e : h.Bond j k) (s : d.tethered (W.point v a j))
    (hx : W.hit f (W.point v a k)) :
    d.tethered (W.point v a k) := by
  obtain ⟨x,hx'⟩ := h.turned_live (rowFrame F v a)
  let t : Branch F f v := ⟨⟨a,x⟩,hx'⟩
  refine d.attach v t k hx ?_
  have hu : d.tether (d.siteAt v t j) := s _ (d.inhabited v t j)
  obtain ⟨q,hq⟩ := (d.profile v t).double_tip h e
  have ht := d.double v t q
  rcases hq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂] at ht
    exact ht.mp hu
  rw [h₁,h₂] at ht
  exact ht.mpr hu

variable (hal : Aligned N.sides pin)

include hal in
theorem along_wire (hw : W.Wire x y T) (s : d.tethered x) : d.tethered y := by
  intro l
  rw [← B.address_wire d.physical hal hw l]
  exact s l

include hal in
theorem every (x : W.Point) (hx : W.hit f x) : d.tethered x := by
  suffices h : Closed (W.starts f) (W.link f) (fun y => W.hit f y ∧ d.tethered y) from
    (least _ _ h _ _ hx).2
  have g := closed (W.starts f) (W.link f)
  constructor
  · intro y hy
    have t := g.1 y hy
    obtain ⟨u,a,c,h,j,hj,rfl⟩ := hy
    exact ⟨t,d.begin_at u h hj t⟩
  rintro y z ⟨hy,hh⟩ he
  have t := g.2 y z hy he
  refine ⟨t,?_⟩
  rcases he with ⟨s,b,rfl,rfl⟩|⟨s,b,rfl,rfl⟩|⟨u,a,c,h,j,k,e,rfl,rfl⟩
  · exact d.along_wire hal (.forward s b) hh
  · exact d.along_wire hal (.backward s b) hh
  exact d.along_pair u h e hh t

include hal in
theorem unhit (h : ¬d.tether (d.siteAt v p i)) : ¬ W.hit f (spot v p i) :=
  fun hx => h (d.every hal _ hx _ (d.inhabited v p i))

end Source

end Plan.Viewed
end Holant.Pauli.Sites.Selection
