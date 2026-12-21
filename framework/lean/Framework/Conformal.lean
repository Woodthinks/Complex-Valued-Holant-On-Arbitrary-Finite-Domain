import Framework.Isoclinic

/-! Polarization on a real matrix space. The word conformal here
includes the zero matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
noncomputable section
namespace Holant.Framework.Clifford
open Matrix Euclidean Submodule
variable {R : Type} [Fintype R] [DecidableEq R] {A B C : Matrix R R ℝ}

def Scalar (A : Matrix R R ℝ) : Prop := ∃ a : ℝ, A=a • (1 : Matrix R R ℝ)
def Conformal (A : Matrix R R ℝ) : Prop := Scalar (Aᵀ*A)
def polar (A B : Matrix R R ℝ) := Aᵀ*B+Bᵀ*A

namespace Scalar

omit [Fintype R] in
theorem zero : Scalar (0 : Matrix R R ℝ) := ⟨0,(zero_smul _ _).symm⟩

omit [Fintype R] in
theorem one : Scalar (1 : Matrix R R ℝ) := ⟨1,(one_smul _ _).symm⟩

omit [Fintype R] in
theorem add (a : Scalar A) (b : Scalar B) : Scalar (A+B) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a+b,(add_smul _ _ _).symm⟩

omit [Fintype R] in
theorem sub (a : Scalar A) (b : Scalar B) : Scalar (A-B) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a-b,(sub_smul _ _ _).symm⟩

omit [Fintype R] in
theorem smul (a : Scalar A) (c : ℝ) : Scalar (c • A) := by
  obtain ⟨a,rfl⟩ := a
  exact ⟨c*a,smul_smul _ _ _⟩

end Scalar

namespace Conformal
theorem zero : Conformal (0 : Matrix R R ℝ) := by
  unfold Conformal
  rw [Matrix.mul_zero]
  exact Scalar.zero

theorem mul (a : Conformal A) (b : Conformal B) : Conformal (A*B) := by
  obtain ⟨c,e⟩ := a
  unfold Conformal
  rw [transpose_mul,← mul_assoc,mul_assoc Bᵀ,e,Matrix.mul_smul,mul_one,Matrix.smul_mul]
  exact Scalar.smul b c

theorem smul (a : Conformal A) (c : ℝ) : Conformal (c • A) := by
  unfold Conformal
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul]
  exact Scalar.smul (Scalar.smul a c) c

theorem unit (a : Conformal A) (n : A ≠ 0) : IsUnit A := by
  obtain ⟨c,e⟩ := a
  have p : c ≠ 0 := fun z => gram_ne n (by rw [e,z,zero_smul])
  exact Rows.full_rank (scalar_rank p e).ge

theorem transpose (a : Conformal A) : Conformal Aᵀ := by
  by_cases z : A=0
  · rw [z,transpose_zero]; exact zero
  have u := a.unit z
  obtain ⟨c,e⟩ := a
  refine ⟨c,u.mul_left_inj.mp ?_⟩
  rw [transpose_transpose,mul_assoc,e,Matrix.mul_smul,mul_one,Matrix.smul_mul,one_mul]

theorem inv (a : Conformal A) (n : A ≠ 0) : Conformal A⁻¹ := by
  have b := a.transpose
  obtain ⟨c,e⟩ := a
  have p : c ≠ 0 := fun z => gram_ne n (by rw [e,z,zero_smul])
  have t : (c⁻¹ • Aᵀ)*A=1 := by rw [Matrix.smul_mul,e,inv_smul_smul₀ p]
  rw [Matrix.inv_eq_left_inv t]
  exact b.smul _

theorem norm [Nonempty R] (a : Conformal A) (n : A ≠ 0) :
    ∃ c : ℝ, 0<c ∧ Ortho (c • A) := by
  obtain ⟨c,e⟩ := a
  have p : c ≠ 0 := fun z => gram_ne n (by rw [e,z,zero_smul])
  have g : (Aᵀ*A).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨i⟩ := ‹Nonempty R›
  have s : 0 ≤ c := by simpa [e] using (g.diag_nonneg (i := i))
  obtain ⟨k,t,v⟩ := normalize (s.lt_of_ne p.symm) e
  exact ⟨k,t,v,mul_eq_one_comm.mp v⟩

theorem pairing (a : Conformal A) (b : Conformal B) (h : Conformal (1+Aᵀ*B)) :
    Scalar (polar A B) := by
  have m := a.transpose.mul b
  have s := (Scalar.sub (Scalar.sub h Scalar.one) m)
  rw [transpose_add,transpose_one,add_mul,one_mul,mul_add,mul_one,
    transpose_mul,transpose_transpose] at s
  unfold polar
  convert s using 1
  abel

end Conformal

end Holant.Framework.Clifford
