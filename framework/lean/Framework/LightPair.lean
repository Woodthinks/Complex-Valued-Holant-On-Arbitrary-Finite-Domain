import Framework.LatePass

/-! A hyperbolic pair and a fixed orthogonal vector on every state set of cardinality at least three. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.Late
open Matrix

variable {D : Type} [DecidableEq D] (x y : D)

def col (v : D) : D → ℂ :=
  if v=x then Pi.single x 1+Pi.single y Complex.I
  else if v=y then Pi.single x 1+Pi.single y (-Complex.I)
  else Pi.single v 1

variable [Fintype D] {x y} (p : x ≠ y)
include p

theorem rule (i j : D) : col x y i ⬝ᵥ col x y j ≠ 0 ↔ j=Equiv.swap x y i := by
  have yn : y ≠ x := p.symm
  by_cases h : i=x
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases a : j=x
    · subst j
      simp [col,p,yn,Complex.I_mul_I]
    by_cases b : j=y
    · subst j
      norm_num [col,add_dotProduct,single_dotProduct,Pi.single_apply,p,yn,Complex.I_mul_I]
    simp [col,a,b]
  by_cases k : i=y
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases a : j=x
    · subst j
      norm_num [col,add_dotProduct,single_dotProduct,Pi.single_apply,p,yn,Complex.I_mul_I]
    by_cases b : j=y
    · subst j
      simp [col,p,yn,Complex.I_mul_I]
    simp [col,a,b,yn]
  rw [Equiv.swap_apply_of_ne_of_ne h k]
  by_cases a : j=x
  · subst j
    simp [col,h,k,Ne.symm h]
  by_cases b : j=y
  · subst j
    simp [col,h,k,yn,Ne.symm k]
  simp [col,h,k,a,b,Pi.single_apply,eq_comm]

def basis (p : x ≠ y) : Letters D D where
  U := Matrix.of fun d i => col x y i d
  τ := Equiv.swap x y
  inv := Equiv.swap_apply_self _ _
  size := rfl
  rule := rule p

def polar {z : D} (r : z ≠ x) (s : z ≠ y) (p : x ≠ y) : Axis (basis p) where
  u := x
  v := z
  moves := by change Equiv.swap _ _ _ ≠ _;rw [Equiv.swap_apply_left];exact p.symm
  fixed := Equiv.swap_apply_of_ne_of_ne r s

theorem integral : Axis.Integral (basis p) := by
  have l : IsAlgebraic ℚ Complex.I := by
    apply IsIntegral.isAlgebraic
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact (IsAlgebraic.neg isAlgebraic_one).isIntegral
  have e (i : D) (a : ℂ) (b : IsAlgebraic ℚ a) (d : D) :
      IsAlgebraic ℚ ((Pi.single i a : D → ℂ) d) := by
    rw [Pi.single_apply]
    split
    · exact b
    exact isAlgebraic_zero
  intro i j
  change IsAlgebraic ℚ (col x y j i)
  unfold col
  split
  · exact (e _ _ isAlgebraic_one _).add (e _ _ l _)
  split
  · exact (e _ _ isAlgebraic_one _).add (e _ _ l.neg _)
  exact e _ _ isAlgebraic_one _

theorem anchors {z : D} (r : z ≠ x) (s : z ≠ y) : (polar r s p).Anchors := by
  refine ⟨x,z,?_⟩
  simp [polar,basis,col,p,r,s,r.symm]

end Holant.Framework.Late
