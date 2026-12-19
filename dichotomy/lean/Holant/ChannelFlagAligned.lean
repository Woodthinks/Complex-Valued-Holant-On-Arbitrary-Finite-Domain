import Holant.ChannelFlagChange
import Holant.ChannelFlagJoint

/-!
# Reduction to the product frames of the graph

All remaining corrections can be made separately on individual
position spaces. The original total-label test is then recovered
by conjugating through the associated graded of the adapted frame.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber Controlled
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


  (F : C → Format D)
variable {g : Group K C D} {w : C → D → ℝ} {f d : Input K D I}


abbrev ArrayFrame (F : C → Format D) (K : Type) [Field K] :=
  ∀ c, Format.Coord K (F c)

abbrev Charts (F : C → Format D) (g : Group K C D) (w : C → D → ℝ) :=
  ∀ c, (F c).Split (g c) (w c)

def joined (a : ArrayFrame F K) : Group K C D := fun c => (F c).joint (a c)

namespace Charts

variable {F}

def levels (a : Charts F g w) : C → D → ℝ := fun c => Format.Split.levels (a c)

def frame (a : Charts F g w) : ArrayFrame F K := fun c => Format.Split.coords (a c)

def Fits (a : Charts F g w) (r : ArrayFrame F K) :=
  ∀ c, Format.Split.Fits (a c) (r c)

theorem filtered (a : Charts F g w) : Packed.Filtered (levels a) w (g*(joined F (frame a))⁻¹) :=
  fun c => Format.Split.adapted (a c)

theorem respects (a : Charts F g w) (hp : ∀ c, (F c).Refines (p c)) :
    Respects p (joined F (frame a)) :=
  fun c => (hp c).joint_preserves (Format.Split.coords_preserve (a c))

theorem centered (a : Charts F g w) (hp : ∀ c, (F c).Refines (p c))
    (hg : Respects p g) (hw : Centered p w) : Centered p (levels a) :=
  (hg.mul p ((respects p a hp).inv p)).centered p (filtered a) hw

theorem safe (a : Charts F g w) (hs : Safe pin (Many.Local.act pin g f) w) :
    Safe pin (Many.Local.act pin (joined F (frame a)) f) (levels a) :=
  safe_back pin (filtered a) hs

theorem corrected (a : Charts F g w) (hp : ∀ c, (F c).Refines (p c)) (hg : Respects p g)
    {r : ArrayFrame F K} (hr : Fits a r)
    (hf : Fixed pin (Many.Local.act pin (joined F (r*frame a)) f) (levels a)) :
    ∃ b, Respects p b ∧ Packed.Filtered w w b ∧
      Fixed pin (Many.Local.act pin b (Many.Local.act pin g f)) w := by
  have he : joined F (r*frame a) = joined F r * joined F (frame a) :=
    funext fun c => Format.joint_mul _ _
  rw [he] at hf
  exact Physical.corrected pin p hg (respects p a hp) (filtered a)
    (fun c => (hp c).joint_preserves (hr c).1)
    (fun c => Format.Split.iso (a c) (hr c)) hf

end Charts

end Physical

end Holant.Channel.Filtration