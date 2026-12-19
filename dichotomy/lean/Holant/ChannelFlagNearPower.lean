import Holant.ChannelFlagNearMid
import Holant.ChannelFlagNearEdge

/-! Intertwiners are preserved by taking the odd-order midpoint. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {u : X → ℝ} {v : Y → ℝ}


variable {A A' : (Matrix X X K)ˣ} {B B' : (Matrix Y Y K)ˣ} {M : Map K X Y}

theorem Intertwines.difference (h : Intertwines u v M A B) (k : Intertwines u v M A' B') :
    (B' * B⁻¹).val * grade u v M.val = grade u v M.val * (A' * A⁻¹).val := by
  have he : B.inv * grade u v M.val = M.val * A.inv := by
    calc
      _ = B.inv * (B.val * M.val * A.inv) := by rw [h.equation]
      _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,B.inv_val,Matrix.one_mul]
  change B'.val * B.inv * _ = _ * (A'.val * A.inv)
  unfold Intertwines at k
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,k,Matrix.mul_assoc]

theorem Intertwines.iterate (h : Intertwines u v M A B) (k : Intertwines u v M A' B') (m : ℕ) :
    Intertwines u v M ((A' * A⁻¹)^m * A) ((B' * B⁻¹)^m * B) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    unfold Intertwines at ih ⊢
    rw [pow_succ',pow_succ' (A' * _),mul_assoc,mul_assoc (A' * _),
      Units.val_mul,Units.val_mul (A' * _),Matrix.mul_assoc,ih,← Matrix.mul_assoc,
      h.difference k,Matrix.mul_assoc]

theorem Intertwines.midpoint (h : Intertwines u v M A B) (k : Intertwines u v M A' B') :
    Intertwines u v M (Link.midpoint A A') (Link.midpoint B B') := by
  have he : Fintype.card X = Fintype.card Y := M.card_le.antisymm M.inv.card_le
  rw [Link.midpoint,Link.midpoint,he]
  exact h.iterate k _

end Holant.Channel.Filtration.Link
