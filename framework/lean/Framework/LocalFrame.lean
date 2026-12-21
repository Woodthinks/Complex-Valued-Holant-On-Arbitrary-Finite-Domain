import Framework.Moment

/-! Full binary span supplies an orthogonal frame up to a scalar at every point of the algebraic orbit closure. A nonvanishing entry is selected after specializing the orbit point. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace Holant.Framework.Frames
open Matrix Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

structure Chart where
  V : Point F → Matrix D D ℂ
  z : Point F → ℂ
  reg : ∀ i j, Regular (fun y => V y i j)
  regz : Regular z
  rule : ∀ U : Matrix D D ℂ, U*Uᵀ=1 → ∃ t : ℂ, V (point F U)=t • U ∧ z (point F U)=t^2

variable {F}
theorem holds {f g : Point F → ℂ} (a : Regular f) (b : Regular g)
    (m : ∀ U : Matrix D D ℂ, U*Uᵀ=1 → f (point F U)=g (point F U))
    {y : Point F} (k : y ∈ hull (orbit F)) : f y=g y := by
  apply sub_eq_zero.mp
  apply (a.sub b).transfer k
  rintro _ ⟨U,p,rfl⟩
  exact sub_eq_zero.mpr (m _ p)

theorem charts [Nonempty D] (h : Spaces.on F (Fin 2)=⊤)
    {y : Point F} (k : y ∈ hull (orbit F)) : ∃ c : Chart F, c.z y ≠ 0 := by
  obtain ⟨i⟩ := (inferInstance : Nonempty D)
  choose q r t using quadratic F h i
  have relation : (∑ j, q j i j y)=1 := by
    apply holds (Regular.sum (fun j => r j i j)) (Regular.const _) _ k
    intro U p
    simp only [t _ _ _ U p]
    change (U*Uᵀ) i i=1
    rw [p,one_apply_eq]
  obtain ⟨j,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ j, q j i j y) ≠ 0 by rw [relation];exact one_ne_zero)
  let V := fun z => Matrix.of (fun u v => q j u v z)
  refine ⟨⟨V,q j i j,r j,r j i j,fun U p => ?_⟩,m⟩
  refine ⟨U i j,?_,?_⟩
  · ext s b;exact t _ _ _ U p
  rw [t _ _ _ U p,pow_two]

namespace Chart
variable (c : Chart F)

theorem gram {y : Point F} (k : y ∈ hull (orbit F)) :
    c.V y*(c.V y)ᵀ=c.z y • (1:Matrix D D ℂ) := by
  ext i j
  have e : Regular (fun w => (c.V w * (c.V w)ᵀ) i j) :=
    Regular.sum (fun t => (c.reg i t).mul (c.reg j t))
  rw [Matrix.smul_apply,smul_eq_mul]
  refine holds e (c.regz.mul (Regular.const _)) ?_ k
  intro U h
  obtain ⟨t,r,b⟩ := c.rule U h
  rw [r,b,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,h,smul_smul,pow_two,
    Matrix.smul_apply,smul_eq_mul]

theorem regular_entry (l : Coord F) : Regular (fun y => point F (c.V y) l) :=
  Regular.sum fun x => (Regular.const (F.entry l.1 x)).mul
    (Regular.prod fun j => c.reg (x j) (l.2 j))

end Chart

end Holant.Framework.Frames
