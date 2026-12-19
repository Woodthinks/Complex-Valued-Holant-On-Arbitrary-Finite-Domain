import Holant.ChannelFlagTileRead
import Holant.ChannelFlagBudget

/-!
# Fine presentations of local arrays

A presentation only lists the supported fine tuples. The inessential
coefficients can be absorbed into their registered factors.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

structure Survey (E : R → Format D) (s : R → Bool) (f d : Local.Data K R D) where
  T : Type
  fine : T → Fine E
  tile : ∀ t, Tile (fine t) K
  represents : ∀ t, (tile t).Represents s f d
  cover : ∀ x, f x ≠ 0 → ∃ t, x ∈ Set.range (fine t).row

namespace Survey

variable {s : R → Bool} {f d : Local.Data K R D} (L : Survey E s f d)
    {g : Group K R D} {w : R → D → ℝ} (a : Charts E g w)

def form (t : L.T) := (L.tile t).form s

theorem tested {B : SiteFrame E K}
    (hs : ∀ x, Local.action (Fine.acts s false B) f x ≠ 0 →
      (∑ i, signed (s i) (Charts.levels a i (x i))) ≤ 0)
    (t : L.T) (x : (L.form t).Key) (hx : (L.form t).primal B x ≠ 0) :
    (L.form t).weight (Charts.level a) x ≤ -(L.fine t).offset s a := by
  have ht := hs _ (((L.tile t).read (L.represents t) false B x).trans_ne hx)
  rw [(L.tile t).balance s a x] at ht
  change ((L.tile t).form s).weight (Charts.level a) x ≤ _
  linarith

theorem tested_dual {B : SiteFrame E K}
    (hs : ∀ x, Local.action (Fine.acts s true B) d x ≠ 0 →
      0 ≤ (∑ i, signed (s i) (Charts.levels a i (x i))))
    (t : L.T) (x : (L.form t).Key) (hx : (L.form t).dual B x ≠ 0) :
    -(L.fine t).offset s a ≤ (L.form t).weight (Charts.level a) x := by
  have ht := hs _ (((L.tile t).read (L.represents t) true B x).trans_ne hx)
  rw [(L.tile t).balance s a x] at ht
  change _ ≤ ((L.tile t).form s).weight (Charts.level a) x
  linarith

theorem solved {B : SiteFrame E K}
    (hs : ∀ t x, (L.form t).primal B x ≠ 0 →
      (L.form t).weight (Charts.level a) x = -(L.fine t).offset s a)
    (y : R → D) (hy : Local.action (Fine.acts s false B) f y ≠ 0) :
    (∑ i, signed (s i) (Charts.levels a i (y i))) = 0 := by
  obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨t,ht⟩ := L.cover _ (right_ne_zero_of_mul hz)
  have he := ((L.fine t).stable s false B y z (left_ne_zero_of_mul hz)).mpr ht
  rw [← (L.tile t).range_row s] at he
  obtain ⟨x,rfl⟩ := he
  have hn : (L.form t).primal B x ≠ 0 :=
    ((L.tile t).read (L.represents t) false B x).symm.trans_ne hy
  exact ((L.tile t).balance s a x).trans ((congrArg (· + _) (hs _ _ hn)).trans (neg_add_cancel _))

end Survey


end Physical

end Holant.Channel.Filtration