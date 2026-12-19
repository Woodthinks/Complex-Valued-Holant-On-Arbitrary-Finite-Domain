import Holant.ChannelFlagFineStable
import Holant.ChannelFlagFineOffset
import Holant.ChannelFlagTile

/-!
# Product formula on a supported fine tuple

The initial factorization gives the two physical arrays in every
new product frame. A single scalar offset accounts for centering.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

namespace Tile

variable {A : Fine E} (P : Tile A K)

variable {g : Group K R D} {w : R → D → ℝ}

def Represents (s : R → Bool) (f d : Local.Data K R D) : Prop :=
  ∀ rev x, (if rev then d else f) (P.row s x) = (P.form s).raw rev x

theorem read {s : R → Bool} {f d : Local.Data K R D}
    (h : P.Represents s f d) (rev : Bool) (B : SiteFrame E K) (x : (P.form s).Key) :
    Local.action (Fine.acts s rev B) (if rev then d else f) (P.row s x) =
      (P.form s).value rev B x := by
  rw [Link.Form.expand,Local.action]
  symm
  refine Fintype.sum_of_injective _ (P.row s).injective _ _ ?_ ?_
  · intro y hy
    apply mul_eq_zero_of_left
    apply not_ne_iff.mp
    intro hn
    rw [P.range_row] at hy
    exact hy ((A.stable s rev B _ y hn).mp ⟨_,rfl⟩)
  · intro y
    rw [P.kernel,h]

omit [DecidableEq R] in
theorem balance (s : R → Bool) (a : Charts E g w) (x : (P.form s).Key) :
    (∑ i, signed (s i) (Charts.levels a i (P.row s x i))) =
      (P.form s).weight (Charts.level a) x + A.offset s a := by
  obtain ⟨x,rfl⟩ := (P.pack s).surjective x
  rw [row_pack,A.balance,Fine.weight,← P.ord.sum_comp,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Link.Form.weight,Rigid.score]
  apply congrArg (· + _)
  apply congrArg (_ + ·)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  change signed (s (P.ord (.inr (.inl r))).1) _ + signed _ _ =
    signed _ _ - signed (!s (P.ord (.inr (.inl r))).1) _
  cases h : s (P.ord (.inr (.inl r))).1 <;> simp [signed,sub_eq_add_neg,add_comm] <;> rfl

end Tile


end Physical

end Holant.Channel.Filtration