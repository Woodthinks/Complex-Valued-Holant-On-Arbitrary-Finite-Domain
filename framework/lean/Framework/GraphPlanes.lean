import Framework.Conformal

/-! Graph coordinates for the half-dimensional case. The starting
hypothesis is pairwise isoclinicity including the horizontal frame. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace Holant.Framework.Clifford
open Matrix Submodule Euclidean
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {X Y U V : Matrix D R ℝ} {A B C E : Matrix R R ℝ}

omit [DecidableEq R] in
theorem block_gram (e : X*Xᵀ + Y*Yᵀ = 1) (U V : Matrix D R ℝ) :
    (Xᵀ*U)ᵀ*(Xᵀ*V) + (Yᵀ*U)ᵀ*(Yᵀ*V) = Uᵀ*V := by
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,Matrix.mul_assoc Uᵀ X,
    Matrix.mul_assoc Uᵀ Y,← Matrix.mul_add,e,Matrix.mul_one]

theorem vertical (e : X*Xᵀ+Y*Yᵀ=1) (h : Conformal (Xᵀ*U)) (q : Scalar (Uᵀ*U)) :
    Conformal (Yᵀ*U) := by
  rw [← block_gram e] at q
  simpa only [Conformal,add_sub_cancel_left] using Scalar.sub q h

theorem graph (e : X*Xᵀ+Y*Yᵀ=1) (h : Conformal (Xᵀ*U)) :
    Xᵀ*U=0 ∧ U=Y*(Yᵀ*U) ∨
    IsUnit (Xᵀ*U) ∧ U=(X+Y*(Yᵀ*U*(Xᵀ*U)⁻¹))*(Xᵀ*U) := by
  have p : X*(Xᵀ*U) + Y*(Yᵀ*U)=U := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.add_mul,e,Matrix.one_mul]
  by_cases z : Xᵀ*U=0
  · exact Or.inl ⟨z,by simpa only [z,Matrix.mul_zero,zero_add] using p.symm⟩
  have u := h.unit z
  refine Or.inr ⟨u,?_⟩
  rw [Matrix.add_mul,Matrix.mul_assoc Y,Matrix.mul_assoc (Yᵀ*U),
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp u),Matrix.mul_one,p]

theorem cross (a : Conformal A) (c : Conformal C) (na : A ≠ 0) (nc : C ≠ 0)
    (d : Conformal (Aᵀ*C+Bᵀ*E)) : Conformal (1+(B*A⁻¹)ᵀ*(E*C⁻¹)) := by
  have t := ((a.inv na).transpose.mul d).mul (c.inv nc)
  have p : A*A⁻¹=1 := Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det _).mp (a.unit na))
  have q : C*C⁻¹=1 := Matrix.mul_nonsing_inv C ((isUnit_iff_isUnit_det _).mp (c.unit nc))
  rw [mul_add,← mul_assoc,← transpose_mul,p,transpose_one,one_mul,add_mul,q] at t
  simpa only [transpose_mul,Matrix.mul_assoc] using t

def graphs (L : Set (Matrix D R ℝ)) (X Y : Matrix D R ℝ) :=
  {M | ∃ U ∈ L, Xᵀ*U ≠ 0 ∧ Yᵀ*U*(Xᵀ*U)⁻¹=M}

theorem graphs_polar {L : Set (Matrix D R ℝ)}
    (e : X*Xᵀ+Y*Yᵀ=1) (x : X ∈ L) (u : ∀ U ∈ L, Scalar (Uᵀ*U))
    (h : ∀ U ∈ L, ∀ V ∈ L, Conformal (Uᵀ*V)) :
    ∀ A ∈ graphs L X Y, ∀ B ∈ graphs L X Y, Scalar (polar A B) := by
  rintro _ ⟨U,m,n,rfl⟩ _ ⟨V,g,k,rfl⟩
  have a := h X x U m
  have c := h X x V g
  have b := vertical e a (u U m)
  have d := vertical e c (u V g)
  exact (b.mul (a.inv n)).pairing (d.mul (c.inv k)) (cross a c n k (by
    rw [block_gram e]
    exact h U m V g))

theorem polar_span {L : Set (Matrix R R ℝ)} (h : ∀ B ∈ L, Scalar (polar A B))
    (b : B ∈ span ℝ L) : Scalar (polar A B) := by
  induction b using span_induction with
  | mem _ m => exact h _ m
  | zero => simpa [polar] using (Scalar.zero (R := R))
  | add u v _ _ hu hv =>
    unfold polar at *
    rw [transpose_add,mul_add,add_mul,add_add_add_comm]
    exact hu.add hv
  | smul c u _ hu =>
    unfold polar at *
    rw [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,← smul_add]
    exact hu.smul c

theorem all_polar {L : Set (Matrix R R ℝ)} (h : ∀ A ∈ L, ∀ B ∈ L, Scalar (polar A B)) :
    ∀ A ∈ span ℝ L, ∀ B ∈ span ℝ L, Scalar (polar A B) := by
  intro A a B b
  rw [show polar A B = polar B A from add_comm _ _]
  apply polar_span _ a
  intro C c
  rw [show polar B C = polar C B from add_comm _ _]
  exact polar_span (h C c) b

theorem of_polar (h : Scalar (polar A A)) : Conformal A := by
  have k := h.smul (2⁻¹ : ℝ)
  unfold polar at k
  rw [← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at k
  exact k

end Holant.Framework.Clifford
