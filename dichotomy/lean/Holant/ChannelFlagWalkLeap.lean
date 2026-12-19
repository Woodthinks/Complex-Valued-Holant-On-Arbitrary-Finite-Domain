import Holant.ChannelFlagWalkPair
import Holant.ChannelFlagWalkMate
import Holant.ChannelFlagWalkFlip
import Holant.ChannelFlagWalkHit

/-! Unregistered physical factors lift in both signs. Traversing a factor in
the opposite direction uses the reverse pair, followed by an ordinary wire. -/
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

variable (hal : Aligned N.sides pin) (ho : W.Opposite F)
  (hr : W.Recurrent f) {n : ℕ} (hp : W.Period f n) (hn : 0 < n)

abbrev arrow (q : (d.profile v p).L) :
    Map ℂ (Channel.Filtration.Physical.Carrier (formats P d.physical)
      (d.siteAt v p ((d.profile v p).first q)))
      (Channel.Filtration.Physical.Carrier (formats P d.physical)
      (d.siteAt v p ((d.profile v p).last q))) := (d.tile v p).M q

theorem cutoff (q : (d.profile v p).L) :
    let R := (d.profile v p).first q
    let L := (d.profile v p).last q
    let Q : Matrix (SpaceAt (spot v p R)) (SpaceAt (spot v p L)) ℂ :=
      ((d.profile v p).Q q.val).W
    let U := B.onSite d.physical (spot v p R) (d.marksAt v p R)
    let V' := B.onSite d.physical (spot v p L) (d.marksAt v p L)
    (d.arrow v p q).Scaled ∧
    Q * B.dualFrameAt d.physical (spot v p L) (d.marksAt v p L) =
      U * (d.arrow v p q).valᵀ ∧
    Qᵀ * B.dualFrameAt d.physical (spot v p R) (d.marksAt v p R) =
      V' * (d.arrow v p q).val := by
  have e := (d.profile v p).entries (d.region v p)
    (B.fields d.physical v p.val.1 p.val.2)
    (B.viewAt d.physical v p.val.1 p.val.2)
    (B.witness d.physical v p.val.1 p.val.2)
    (d.nonzero v p) q
  exact (d.profile v p).transfer (B.viewAt d.physical v p.val.1 p.val.2)
    (B.witness d.physical v p.val.1 p.val.2)
    (d.nonzero v p) q (d.arrow v p q) e.1

include hal ho hr hp hn in
theorem both (q : (d.profile v p).L)
    (ht : ¬d.tether (d.siteAt v p ((d.profile v p).first q))) :
    let a := d.forms ⟨v,p⟩
    B.ticket d.physical f (a.src q,a.a q) (a.dst q,a.b q) (a.M q) ∧
    B.ticket d.physical f (a.dst q,!a.b q) (a.src q,!a.a q) (a.M q).dual.inv := by
  let G := d.profile v p
  let i := G.first q
  let j := G.last q
  have hx := d.unhit v p i hal ht
  have hy := d.unhit v p j hal (fun h => ht ((d.double v p q).mpr h))
  obtain ⟨hs,hl,hk⟩ := d.cutoff v p q
  constructor
  · refine B.crossed d.physical hal ho d.normal hr hp hn
      (x := spot v p i) (y := spot v p j) (s := d.marksAt v p i) (t := d.marksAt v p j)
      (G.Q q.val).W (d.arrow v p q) ?_ hl hs hx hy
    exact fun _ _ hw => .pair v p.val.1 G.c G.ready i j q.val.property.1 (G.Q q.val) hw
  change B.ticket d.physical f (d.siteAt v p j,!(pin (spot v p j).1).2)
    (d.siteAt v p i,!!(pin (spot v p i).1).2) (d.arrow v p q).dual.inv
  rw [Bool.not_not]
  refine B.crossed d.physical hal ho d.normal hr hp hn
    (x := spot v p j) (y := spot v p i) (s := d.marksAt v p j) (t := d.marksAt v p i)
    (G.Q q.val).Wᵀ (d.arrow v p q).dual.inv ?_ hk hs.dual.reverse hy hx
  obtain ⟨R,hR⟩ := (G.Q q.val).reverse_step
  intro u T hw
  have hh := Leap.pair v p.val.1 G.c G.ready j i q.val.property.1.flip R hw
  rw [hR] at hh
  exact hh

include hal ho hr hp hn in
theorem steps : Compressed.linked (Link.Form.Occurs d.forms) (Link.Form.Seeds d.forms)
    (B.name d.physical) Prod.fst (B.frame d.physical) f := by
  intro x y a b M e ht
  cases e with
  | pair t q => exact d.both t.1 t.2 hal ho hr hp hn q ht

end Source

end Plan.Viewed
end Holant.Pauli.Sites.Selection
