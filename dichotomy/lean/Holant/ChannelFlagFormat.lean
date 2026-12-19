import Holant.ChannelFlagFrameSum
import Holant.ChannelFlagPhysicalSplit

/-!
# The physical edge format

Coordinates first specify a classical block and then a word on its
tensor positions. The individual position labels together determine
the total weight, which may coincide on different blocks.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

structure Format (D : Type) where
  Block : Type
  [fb : Fintype Block]
  [db : DecidableEq Block]
  Pos : Block → Type
  [fp : ∀ b, Fintype (Pos b)]
  [dp : ∀ b, DecidableEq (Pos b)]
  X : ∀ b, Pos b → Type
  [fx : ∀ b i, Fintype (X b i)]
  [dx : ∀ b i, DecidableEq (X b i)]
  [nx : ∀ b i, Nonempty (X b i)]
  cover : (Σ b, Axes.Word (X b)) ≃ D
  mark : ∀ b i, X b i → D

namespace Format

attribute [instance] fb db fp dp fx dx nx

variable (F : Format D)

def slot (b : F.Block) := Sum.slot F.cover b

def Refines (p : D → D) : Prop :=
  ∀ b (x y : Axes.Word (F.X b)), (∀ i, F.mark b i (x i) = F.mark b i (y i)) →
    p (F.slot b x) = p (F.slot b y)

abbrev Coord (K : Type) [Field K] (F : Format D) :=
  ∀ b, Axes.Changes K (F.X b)

def joint (q : Coord K F) := Sum.sumFrame F.cover (fun b => Axes.together (q b))

def Preserves (q : Coord K F) : Prop :=
  ∀ b i, InBlocks (F.mark b i) (q b i)

def Found (g : (Matrix D D K)ˣ) (w : D → ℝ) :=
  ∀ b, Axes.Scanned (F.slot b) g w (F.mark b)

abbrev Split (g : (Matrix D D K)ˣ) (w : D → ℝ) :=
  ∀ b, Axes.Chart (F.slot b) g w (F.mark b)

variable {F} {g : (Matrix D D K)ˣ} {w : D → ℝ} {p : D → D}

theorem Found.split (h : F.Found g w) : Nonempty (F.Split g w) := by
  have hn (b : F.Block) : Nonempty (Axes.Word (F.X b)) :=
    ⟨fun i => Classical.choice (F.nx b i)⟩
  exact ⟨fun b => Classical.choice (Axes.chart _ _ _ (h b))⟩

omit [Fintype D] [DecidableEq D] in
theorem Refines.stays (h : F.Refines p) (b : F.Block) {M : Axes.Ops K (F.X b)}
    (hs : ∀ i, Sum.Inside (F.mark b i) (M i)) :
    Sum.Inside (p ∘ F.slot b) (Axes.tensor M) := by
  intro x y hz
  exact h b x y fun i => hs i _ _ (fun e => hz (prod_eq_zero (mem_univ i) e))

theorem Refines.joint_preserves (h : F.Refines p) {q : Coord K F} (he : F.Preserves q) :
    Fiber.Preserves p (F.joint q) := by
  apply Sum.respects
  intro b
  exact ⟨h.stays b (M := fun i => (q b i).val) (fun i => (he b i).1),
    h.stays b (M := fun i => (q b i).inv) (fun i => (he b i).2)⟩

namespace Split

def coords (a : F.Split g w) : Coord K F := fun b => (a b).q

def levels (a : F.Split g w) : D → ℝ :=
  Sum.levels F.cover (fun b => Axes.height (a b).v (a b).c)

theorem coords_preserve (a : F.Split g w) : F.Preserves (coords a) :=
  fun b => (a b).labels

theorem adapted (a : F.Split g w) :
    Triangular.Iso (levels a) w (g*(F.joint (coords a))⁻¹) :=
  Sum.iso F.cover (fun b => (a b).forward) (fun b => (a b).backward)

end Split

end Format
end Controlled
end Holant.Channel.Filtration