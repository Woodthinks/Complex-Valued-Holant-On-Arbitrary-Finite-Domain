import Framework.BondTags

/-! The propagation rule along binary transfers follows from two invariant-subspace equations. A radical end forces a free partner. A core end cannot meet a dark end. -/
set_option autoImplicit false
set_option maxHeartbeats 1130000
noncomputable section
namespace Holant.Framework.Reached
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

def Keeps (A B : Matrix D D ℂ) := A*B*A=B*A

variable {A B X Y : Matrix D D ℂ} {x y : Tag}

omit [DecidableEq D] in
theorem mixed (m : Keeps A B) (t : Xᵀ*A=0) (s : A*Y=Y) : Xᵀ*B*Y=0 := by
  have eq : A*B*Y=B*Y := by
    unfold Keeps at m
    rw [← s,← Matrix.mul_assoc (A*B) A Y,m,Matrix.mul_assoc]
  rw [Matrix.mul_assoc,← eq,← Matrix.mul_assoc,← Matrix.mul_assoc,t,Matrix.zero_mul,
    Matrix.zero_mul]

omit [DecidableEq D] in
theorem mirror (h : Xᵀ*B*Y≠0) : Yᵀ*Bᵀ*X≠0 := by
  intro e
  have t := congrArg Matrix.transpose e
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,transpose_zero,
    ← Matrix.mul_assoc] at t
  exact h t

omit [DecidableEq D] in
theorem pair (m : Keeps A B) (n : Keeps A Bᵀ) (u : Fits A x X) (v : Fits A y Y)
    (h : Xᵀ*B*Y≠0) : (x=.radial → y=.free) ∧ (x=.main → y≠.dark) := by
  constructor
  · intro e
    by_contra z
    by_cases l : y=.dark
    · exact mirror h (mixed n (v.kills (.inl l)) (u.inside (.inr e)))
    have b : y=.main ∨ y=.radial := by cases y <;> simp_all
    exact h (mixed m (u.kills (.inr e)) (v.inside b))
  intro e l
  exact mirror h (mixed n (v.kills (.inl l)) (u.inside (.inl e)))

end Holant.Framework.Reached
