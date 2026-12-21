import Framework.Realification

/-! Local contractions for the signed wire, the exchange wire, and
ordinary equality. Bits false and true denote the plus and minus sectors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification
open scoped ComplexConjugate

inductive Wire where
  | signed
  | exchange
  | plain
  deriving DecidableEq

namespace Wire

def matrix : Wire → Bool → Bool → ℂ
  | signed,b,c => if b=c then (if b then -1 else 1) else 0
  | exchange,b,c => if b=c then 0 else 1
  | plain,b,c => if b=c then 1 else 0

def next : Wire → Bool → Bool
  | plain,s => !s
  | _,s => s

def phase : Wire → Bool → ℂ
  | exchange,s => twist s Complex.I
  | _,_ => 1

theorem next_flip (w : Wire) (s : Bool) : w.next (!s) = !(w.next s) := by
  cases w <;> rfl

theorem phase_flip (w : Wire) (s : Bool) : w.phase (!s) = conj (w.phase s) := by
  cases w <;> simp [phase,flip]

theorem matrix_real (w : Wire) (s t : Bool) : conj (w.matrix s t) = w.matrix s t := by
  cases w <;> cases s <;> cases t <;> simp [matrix]

theorem v_mul (s t a b : Bool) :
    v s a * v t b = twist s (if a then Complex.I else 1) *
      twist t (if b then Complex.I else 1) / 2 := by
  have h (i : Bool) : twist i (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    cases i <;> simp
  rw [v,v,map_div₀,map_div₀,h,h,div_mul_div_comm,← sq,sqrt_sq]

theorem contract (w : Wire) (s t : Bool) :
    (∑ b : Bool × Bool, (v s b.1 * v t b.2) * w.matrix b.1 b.2) =
      if t = w.next s then w.phase s else 0 := by
  rw [Fintype.sum_prod_type]
  cases w <;> cases s <;> cases t <;>
    simp [v_mul,matrix,phase,next,Complex.I_mul_I] <;> ring

end Wire
end Holant.Framework.Realification
