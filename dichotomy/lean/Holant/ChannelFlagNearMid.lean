import Holant.ChannelFlagNearFrame

/-! A symmetric midpoint in a unipotent torsor in odd characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Link
open Matrix Finset
open scoped Classical
variable {K X Y : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {u : X → ℝ} {v : Y → ℝ}


def half (K : Type) [Field K] (n : ℕ) := (ringChar K ^ n + 1) / 2

def midpoint (A B : (Matrix X X K)ˣ) : (Matrix X X K)ˣ :=
  (B * A⁻¹) ^ half K (Fintype.card X) * A

theorem mate_midpoint (A B : (Matrix X X K)ˣ) :
    mate (midpoint A B) = midpoint (mate A) (mate B) := by
  simp only [midpoint,map_mul,map_pow,map_inv]

variable {A B : (Matrix X X K)ˣ}

theorem Near.mid (ha : Near u A.val) (hb : Near u B.val) : Near u (midpoint A B).val :=
  ((hb.mul ha.inv).power _).mul ha

theorem Near.half (hp : 2 < ringChar K) (h : Near u A.val) :
    A ^ Link.half K (Fintype.card X) * A ^ Link.half K (Fintype.card X) = A := by
  have hprime := (CharP.char_is_prime_or_zero K (ringChar K)).resolve_right (by omega)
  have ho : Odd (ringChar K ^ Fintype.card X) := (hprime.odd_of_ne_two (by omega)).pow
  have he : Link.half K (Fintype.card X) + Link.half K (Fintype.card X) =
      ringChar K ^ Fintype.card X + 1 := by
    obtain ⟨m,hm⟩ := ho
    unfold Link.half
    omega
  rw [← pow_add,he,pow_succ]
  have ht : A ^ ringChar K ^ Fintype.card X = 1 :=
    Units.ext (h.torsion _ hprime)
  rw [ht,one_mul]

theorem midpoint_symm (hp : 2 < ringChar K) (ha : Near u A.val) (hb : Near u B.val) :
    midpoint A B = midpoint B A := by
  have h : Near u (B*A⁻¹).val := hb.mul ha.inv
  let d := half K (Fintype.card X)
  have he : (A*B⁻¹)^d = ((B*A⁻¹)^d)⁻¹ := by rw [← inv_pow,_root_.mul_inv_rev,inv_inv]
  unfold midpoint
  rw [he,eq_inv_mul_iff_mul_eq,← mul_assoc,h.half hp,inv_mul_cancel_right]

end Holant.Channel.Filtration.Link
