import Holant.ChannelFlagNearFrame

/-! Leading terms of a doubled edge and the dual intertwiner. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {u : X → ℝ} {v : Y → ℝ}


def Map.dual (M : Map K X Y) : Map K X Y where
  val := M.backᵀ
  back := M.valᵀ
  val_back := by rw [← Matrix.transpose_mul,M.val_back,Matrix.transpose_one]
  back_val := by rw [← Matrix.transpose_mul,M.back_val,Matrix.transpose_one]

theorem Map.dual_dual (M : Map K X Y) : M.dual.dual = M := rfl

theorem Map.equivalent {A B : Map K X Y} (h : A.val = B.val) : A = B := by
  have hb : A.back = B.back := by
    calc
      _ = A.back * (B.val * B.back) := by rw [B.val_back,Matrix.mul_one]
      _ = _ := by rw [← h,← Matrix.mul_assoc,A.back_val,Matrix.one_mul]
  cases A; cases B; simp_all

theorem Map.framed_dual (g : (Matrix X X K)ˣ) (h : (Matrix Y Y K)ˣ) (M : Map K X Y) :
    framed (mate g) (mate h) M.dual = (framed g h M).dual := by
  refine Map.equivalent ?_
  change h.invᵀ * M.backᵀ * g.valᵀ = (g.val * M.back * h.inv)ᵀ
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc]

theorem Filtered.dual {M : Map K X Y} (h : Filtered u v M) :
    Filtered (-u) (-v) M.dual := ⟨h.2.mate,h.1.mate⟩

def Intertwines (u : X → ℝ) (v : Y → ℝ) (M : Map K X Y)
    (A : (Matrix X X K)ˣ) (B : (Matrix Y Y K)ˣ) : Prop :=
  B.val * M.val = grade u v M.val * A.val

variable {A : (Matrix X X K)ˣ} {B : (Matrix Y Y K)ˣ} {M : Map K X Y}

theorem Intertwines.equation (h : Intertwines u v M A B) :
    B.val * M.val * A.inv = grade u v M.val := by
  unfold Intertwines at h
  rw [h,Matrix.mul_assoc,A.val_inv,Matrix.mul_one]

theorem Intertwines.reverse (h : Intertwines u v M A B) (hm : Filtered u v M) :
    A.val * M.back = grade v u M.back * B.val := by
  unfold Intertwines at h
  have h₁ : grade v u M.back * grade u v M.val = 1 := by
    rw [← grade_mul hm.2 hm.1,M.back_val,grade_one]
  calc
    _ = grade v u M.back * (grade u v M.val * A.val) * M.back := by
      rw [← Matrix.mul_assoc,h₁,Matrix.one_mul]
    _ = _ := by rw [← h,Matrix.mul_assoc,
      Matrix.mul_assoc,M.val_back,Matrix.mul_one]

theorem Intertwines.dual (h : Intertwines u v M A B) (hm : Filtered u v M) :
    Intertwines (-u) (-v) M.dual (mate A) (mate B) := by
  have he := h.reverse hm
  have h₁ : M.back * B.inv = A.inv * grade v u M.back := by
    calc
      _ = A.inv * (A.val * M.back) * B.inv := by rw [← Matrix.mul_assoc,A.inv_val,Matrix.one_mul]
      _ = _ := by rw [he,Matrix.mul_assoc,Matrix.mul_assoc,B.val_inv,Matrix.mul_one]
  change B.invᵀ * M.backᵀ = grade (-u) (-v) M.backᵀ * A.invᵀ
  rw [grade_mate,← Matrix.transpose_mul,← Matrix.transpose_mul,h₁]

end Holant.Channel.Filtration.Link
