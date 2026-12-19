import Holant.ChannelFlagFormat

/-!
# Local corrections acting on a whole physical edge
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]

namespace Format

variable {F : Format D} {g : (Matrix D D K)ˣ} {w : D → ℝ}

omit [Fintype D] [DecidableEq D] in
theorem Preserves.mul {r q : Coord K F} (hr : F.Preserves r) (hq : F.Preserves q) :
    F.Preserves (r*q) := by
  have hmul {Y : Type} [Fintype Y] {p : Y → D} {A B : Matrix Y Y K}
      (ha : Sum.Inside p A) (hb : Sum.Inside p B) : Sum.Inside p (A*B) := by
    intro i j h
    obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero h
    exact (ha i k (left_ne_zero_of_mul hk)).trans (hb k j (right_ne_zero_of_mul hk))
  exact fun b i => ⟨hmul (hr b i).1 (hq b i).1,hmul (hq b i).2 (hr b i).2⟩

theorem joint_mul (r q : Coord K F) :
    F.joint (r*q) = F.joint r * F.joint q := by
  apply Units.ext
  change Sum.glue F.cover (fun b => Axes.tensor (fun i => (r b i).val * (q b i).val)) =
    Sum.glue F.cover (fun b => (Axes.together (r b)).val) *
    Sum.glue F.cover (fun b => (Axes.together (q b)).val)
  simp only [Sum.glue,Matrix.submatrix_mul_equiv,← Matrix.blockDiagonal'_mul]
  refine congrArg (fun A => (Matrix.blockDiagonal' A).submatrix F.cover.symm F.cover.symm)
    (funext fun b => ?_)
  exact Axes.tensor_mul (fun i => (r b i).val) (fun i => (q b i).val)

namespace Split

variable (h : F.Split g w)

def Fits (r : Coord K F) :=
  F.Preserves r ∧
  ∀ b i, Triangular.Iso ((h b).v i) ((h b).v i) (r b i)

theorem bound (b : F.Block) {M : Axes.Ops K (F.X b)}
    (hm : ∀ i, Down ((h b).v i) ((h b).v i) (M i)) :
    Down (Axes.height (h b).v (h b).c) (Axes.height (h b).v (h b).c) (Axes.tensor M) := by
  intro x y hx
  refine add_le_add (sum_le_sum fun i _ => hm i _ _ ?_) le_rfl
  exact fun e => hx (prod_eq_zero (mem_univ i) e)

theorem iso {r : Coord K F} (hr : Fits h r) :
    Triangular.Iso (levels h) (levels h) (F.joint r) := by
  apply Sum.iso_sum
  intro b
  exact ⟨bound h b (M := fun i => (r b i).val) (fun i => (hr.2 b i).1),
    bound h b (M := fun i => (r b i).inv) (fun i => (hr.2 b i).2)⟩

end Split

end Format
end Controlled
end Holant.Channel.Filtration