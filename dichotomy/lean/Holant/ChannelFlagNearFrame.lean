import Holant.ChannelFlagNearTorsion

/-! Unitriangular changes and the contragredient involution. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {u : X → ℝ} {v : Y → ℝ}


def mate : (Matrix X X K)ˣ →* (Matrix X X K)ˣ where
  toFun := face true
  map_one' := Units.ext (Matrix.transpose_one)
  map_mul' := face_mul true

theorem mate_mate (A : (Matrix X X K)ˣ) : mate (mate A) = A := face_twice true A

theorem mate_face (b : Bool) (A : (Matrix X X K)ˣ) : mate (face b A) = face (!b) A := by
  cases b <;> rfl

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem grade_mate (M : Matrix Y X K) :
    grade (-v) (-u) Mᵀ = (grade u v M)ᵀ := by
  ext i j
  simp only [grade,of_apply,transpose_apply,Pi.neg_apply,neg_inj,eq_comm]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem Down.mate {M : Matrix Y X K} (h : Down u v M) :
    Down (-v) (-u) Mᵀ :=
  fun i j hn => neg_le_neg (h j i hn)

variable {A B : (Matrix X X K)ˣ}

theorem Near.inv (h : Near u A.val) : Near u A.inv := by
  have hd : Down u u A.inv := (Triangular.down_iso (g:=A) h.1).2
  have he := grade_mul h.1 hd
  rw [A.val_inv,grade_one,h.2,Matrix.one_mul] at he
  exact ⟨hd,he.symm⟩

theorem Near.dual (h : Near u A.val) : Near (-u) (mate A).val :=
  ⟨h.inv.1.mate,by
    change grade (-u) (-u) A.invᵀ = 1
    rw [grade_mate,h.inv.2,Matrix.transpose_one]⟩

theorem Near.mul (ha : Near u A.val) (hb : Near u B.val) : Near u (A*B).val :=
  ⟨ha.1.mul hb.1,by rw [Units.val_mul,grade_mul ha.1 hb.1,ha.2,hb.2,Matrix.mul_one]⟩

theorem Near.power (ha : Near u A.val) (n : ℕ) : Near u (A^n).val := by
  induction n with
  | zero => simpa using (near_one (K:=K) u)
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end Holant.Channel.Filtration.Link
