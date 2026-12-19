import Holant.ChannelFlagReachable
import Holant.ChannelFlagTagLevel
import Holant.ChannelFlagAligned

/-!
# Carriers attached to the physical edges

A carrier is indexed by an edge, a classical block, a position and
the label of a weight space on that position. Its flag is centered
independently of every other weight space.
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

abbrev Site (F : C → Format D) :=
  Σ c, Σ b : (F c).Block, Σ _ : (F c).Pos b, D

abbrev Carrier (F : C → Format D) (j : Site F) :=
  Tag.Space ((F j.1).mark j.2.1 j.2.2.1) j.2.2.2

abbrev SiteFrame (F : C → Format D) (K : Type) [Field K] :=
  Link.Frames K (Carrier F)

def restore (B : SiteFrame F K) : ArrayFrame F K := fun c b i =>
  Tag.assemble ((F c).mark b i) fun t => B ⟨c,b,i,t⟩

theorem restore_mul (A B : SiteFrame F K) : restore F (A*B) = restore F A * restore F B := by
  funext c b i
  exact Tag.assemble_mul ((F c).mark b i) (fun t => A ⟨c,b,i,t⟩) (fun t => B ⟨c,b,i,t⟩)

namespace Charts

variable {F}

def level (a : Charts F g w) (j : Site F) : Carrier F j → ℝ :=
  Tag.adjusted ((F j.1).mark j.2.1 j.2.2.1) ((a j.1 j.2.1).v j.2.2.1) j.2.2.2

def base (a : Charts F g w) : SiteFrame F K :=
  fun j => Tag.restrict _ ((a j.1 j.2.1).labels j.2.2.1) j.2.2.2

theorem zero_sum (a : Charts F g w) (j : Site F) : ∑ x, level a j x = 0 :=
  Tag.total _ _ _

theorem original (a : Charts F g w) : restore F (base a) = frame a := by
  funext c b i
  exact Tag.recovered _ ((a c b).labels i)

theorem corrected_sites (a : Charts F g w) (hp : ∀ c, (F c).Refines (p c))
    (hg : Respects p g) {B : SiteFrame F K}
    (hr : ∀ j, Triangular.Iso (level a j) (level a j) (B j))
    (hf : Fixed pin (Many.Local.act pin (joined F (restore F (B*base a))) f) (levels a)) :
    ∃ b, Respects p b ∧ Packed.Filtered w w b ∧
      Fixed pin (Many.Local.act pin b (Many.Local.act pin g f)) w := by
  rw [restore_mul,original] at hf
  apply corrected pin p a hp hg _ hf
  intro c
  exact ⟨fun b i => Tag.assembled _ _,fun b i => Tag.iso ((F c).mark b i) (v := (a c b).v i) (a := fun t => B ⟨c,b,i,t⟩) (fun t => hr ⟨c,b,i,t⟩)⟩

end Charts


end Physical

end Holant.Channel.Filtration