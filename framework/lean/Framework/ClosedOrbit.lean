import Framework.ParityFrame
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Full binary span implies a Zariski closed orthogonal orbit, with arbitrary mixtures of even and odd arities. A common sign suffices for every odd input. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace Holant.Framework.Frames
open Matrix Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

omit [Nonempty D] in
theorem shared_sign {y : Point F} {U : Matrix D D ℂ} (h : U*Uᵀ=1)
    (even : ∀ i : Coord F, Even (degree i) → point F U i=y i)
    (pair : ∀ i j : Coord F, Even (degree i+degree j) →
      point F U i*point F U j=y i*y j) : y ∈ orbit F := by
  by_cases u : point F U=y
  · exact ⟨_,h,u⟩
  obtain ⟨i,a⟩ := Function.ne_iff.mp u
  have k := Nat.not_even_iff_odd.mp (mt (even i) a)
  have m : point F U i= -y i := (sq_eq_sq_iff_eq_or_eq_neg.mp
    (by rw [pow_two,pow_two];exact pair i i (k.add_odd k))).resolve_left a
  have nz : y i ≠ 0 := fun z => a (by rw [m,z,neg_zero])
  refine ⟨(-1:ℂ) • U,?_,?_⟩
  · rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,
      neg_mul_neg,one_mul,one_smul]
  funext j
  rw [scalar]
  rcases Nat.even_or_odd (degree j) with q|q
  · rw [q.neg_one_pow,one_mul,even j q]
  rw [q.neg_one_pow,neg_one_mul]
  have t := pair i j (k.add_odd q)
  rw [m,neg_mul,← mul_neg] at t
  exact mul_left_cancel₀ nz t

theorem full_span (b : Spaces.on F (Fin 2)=⊤) : hull (orbit F)=orbit F := by
  apply Set.Subset.antisymm _ (subset_hull _)
  intro y k
  obtain ⟨c,g⟩ := charts b k
  obtain ⟨t,h⟩ := IsAlgClosed.exists_pow_nat_eq (c.z y) (by decide : 0<2)
  have p : t ≠ 0 := fun w => g (by rw [← h,w];norm_num)
  exact shared_sign (Chart.orthogonal k h p) (Chart.even k h p) (Chart.pair k h p)

theorem closed (b : Spaces.on F (Fin 2)=⊤) : IsClosed (orbit F) := by
  exact full_span b ▸ hull_closed (orbit F)

end Holant.Framework.Frames
