import Holant.ChannelFlagFineRows

/-!
# Individual centering in a fine tuple

The sum of all removed means and the scalar block shifts is independent
of the choice of a word in this tuple.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Physical

open Matrix Finset Fiber Controlled
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] {E : R → Format D}

namespace Fine

variable (A : Fine E)

variable {g : Group K R D} {w : R → D → ℝ}

def offset (s : R → Bool) (a : Charts E g w) :=
  ∑ i, signed (s i) ((∑ j, Tag.avg ((E i).mark (A.block i) j)
    ((a i (A.block i)).v j) (A.label i j)) + (a i (A.block i)).c)

def weight (s : R → Bool) (a : Charts E g w) (x : A.Word) :=
  ∑ j, signed (s j.1) (Charts.level a (A.site j) (x j))

omit [DecidableEq R] in
theorem balance (s : R → Bool) (a : Charts E g w) (x : A.Word) :
    (∑ i, signed (s i) (Charts.levels a i (A.row x i))) =
      A.weight s a x + A.offset s a := by
  rw [weight,offset,Fintype.sum_sigma,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he : Charts.levels a i (A.row x i) =
      (∑ j, (a i (A.block i)).v j (x ⟨i,j⟩).val) + (a i (A.block i)).c :=
    Sum.level_slot (E i).cover (fun b => Axes.height (a i b).v (a i b).c)
      (A.block i) (fun j => (x ⟨i,j⟩).val)
  rw [he]
  cases h : s i <;> simp only [signed,h,Charts.level,site,Tag.adjusted,ite_true,
    Bool.false_eq_true,ite_false,sum_neg_distrib,sum_sub_distrib] <;> ring


end Fine


end Physical

end Holant.Channel.Filtration