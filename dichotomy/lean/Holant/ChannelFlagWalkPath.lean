import Holant.ChannelFlagWalkPower
import Holant.ChannelFlagWalkLift
import Holant.ChannelFlagWalkReturn

/-! Physical signed walks lift to projective transports of actual alternating paths. -/
set_option autoImplicit false
set_option maxHeartbeats 510000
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
variable {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

open Channel.Filtration.Physical (Input)
variable {f : Input ℂ D I} {x y z : W.Point} {n : ℕ}
  {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

open Link

namespace Compressed
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def Leg (f : Input ℂ D I) (x y : W.Point)
    (U : Matrix (SpaceAt x) X ℂ) (V : Matrix (SpaceAt y) Y ℂ) (B : Map ℂ X Y) :=
  ∃ M,W.Travel f x y M ∧ Link.Through U V M B

structure Route (f : Input ℂ D I) (x y : W.Point)
    (U : Matrix (SpaceAt x) X ℂ) (V : Matrix (SpaceAt y) Y ℂ) (B : Map ℂ X Y) : Prop where
  src : ¬W.hit f x
  dst : ¬W.hit f y
  unit : B.Scaled
  there : Leg f x y U V B
  back : Leg f y x V U B.inv

variable {U : Matrix (SpaceAt x) X ℂ} {V' : Matrix (SpaceAt y) Y ℂ}
  {R : Matrix (SpaceAt z) Z ℂ} {B : Map ℂ X Y} {L : Map ℂ Y Z}

namespace Leg

theorem comp (h : Leg f x y U V' B) (k : Leg f y z V' R L) :
    Leg f x z U R (L.comp B) := by
  obtain ⟨_,h₁,h₂⟩ := h
  obtain ⟨_,k₁,k₂⟩ := k
  exact ⟨_,h₁.append k₁,h₂.comp k₂⟩

end Leg

theorem back_comp (B : Map ℂ X Y) (L : Map ℂ Y Z) :
    (L.comp B).inv = B.inv.comp L.inv :=
  Map.equivalent rfl

theorem back_back (B : Map ℂ X Y) : B.inv.inv = B := rfl

namespace Route

theorem comp (h : Route f x y U V' B) (k : Route f y z V' R L) :
    Route f x z U R (L.comp B) := by
  refine ⟨h.src,k.dst,h.unit.comp k.unit,h.there.comp k.there,?_⟩
  rw [back_comp]
  exact Leg.comp k.back h.back

theorem rev (h : Route f x y U V' B) :
    Route f y x V' U B.inv :=
  ⟨h.dst,h.src,h.unit.reverse,h.back,by rw [back_back];exact h.there⟩

theorem order (hp : W.Period f n) {B : Map ℂ X X} (h : Route f x x U U B)
    (hu : Uᴴ * U = 1) : ∃ a : ℂ,B.val ^ n = a • 1 := by
  obtain ⟨L,t,r⟩ := h.there
  obtain ⟨_,e⟩ := hp _ h.src _ t
  exact r.power hu e

theorem leap (h : W.Normalized f A F) (hr : W.Recurrent f)
    (hp : W.Period f n) (hn : 0 < n) (hx : ¬W.hit f x) (hy : ¬W.hit f y)
    (g : W.Leap f x y M) (he : Link.Through U V' M B) (hs : B.Scaled) :
    Route f x y U V' B := by
  obtain ⟨P,c,hP,hc,e⟩ := g.reverse_of_period h hr hp hn hx hy
  exact ⟨hx,hy,hs,⟨_,g.travel,he⟩,⟨P,hP,he.reverse hc e⟩⟩

end Route
end Compressed

end Holant.Pauli.Sites.Selection
