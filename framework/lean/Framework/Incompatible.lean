import Framework.Crossing
import Framework.TwistedTable

/-! Two lifts of the identity monoid with no common upper bound in its fibre. The mixed gadget has a nonscalar, invertible return. -/
set_option autoImplicit false
set_option maxHeartbeats 1090000
noncomputable section
namespace Holant.Framework.Systems
open Matrix Frames

variable {D : Type} [Fintype D] [DecidableEq D]

theorem scalar (F : Alphabet D) [Nonempty D] (h : ∀ i, Signs.Fixed (F.entry i))
    (M) (m : M ∈ binaries (actual F)) : ∃ c : ℂ, M=c • 1 := by
  rw [binary_actual,Paths.mem_binary] at m
  obtain ⟨G,c,rfl⟩ := m
  obtain ⟨a,e⟩ := Signs.scalar F h (M := Structure.bend G) ⟨_,rfl⟩
  exact ⟨c*a,by rw [← e,smul_smul]⟩

theorem copied (U : Matrix D D ℂ) (x : Fin 4 → D) :
    act U (Signs.equality4 D) x=∑ j, ∏ i, U j (x i) := by
  symm
  refine Fintype.sum_of_injective (fun j _ => j)
    (fun a b h => congrFun h (0 : Fin 4)) _ _ (fun y n => ?_) (fun j => ?_)
  · have z : ¬∀ i k, y i=y k := fun k => n ⟨y 0,funext (k 0)⟩
    rw [Signs.equality4,ite_eq_right z,zero_mul]
  simp [Signs.equality4]

abbrev Bit := Fin 2

def motion : Motion Bit where
  U := !![3/5,4/5;-4/5,3/5]
  iso := by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  alg i j := by
    have a := isAlgebraic_ratCast (A := ℂ) ℚ (3/5)
    have b := isAlgebraic_ratCast (A := ℂ) ℚ (4/5)
    have c := isAlgebraic_ratCast (A := ℂ) ℚ (-4/5)
    fin_cases i <;> fin_cases j <;> norm_num at a b c ⊢ <;> assumption

def rotated := act motion.U (Signs.equality4 Bit)

def conflict : Matrix Bit Bit ℂ :=
  Matrix.of fun i j => rotated (front j (fun _ => i))

theorem conflict_eq : conflict=!![337/625,-84/625;84/625,337/625] := by
  ext i j
  rw [conflict,of_apply,rotated,copied,Fin.sum_univ_two,Fin.prod_univ_four,Fin.prod_univ_four]
  have m : front j (fun _ => i) = ![j,i,i,i] := by funext t;fin_cases t <;> rfl
  rw [m]
  fin_cases i <;> fin_cases j <;> norm_num [motion]

theorem unit : IsUnit conflict := by
  rw [conflict_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two]
  norm_num

theorem nonscalar (c : ℂ) : conflict ≠ c • 1 := by
  intro h
  have p := congrArg (fun M => M (0:Bit) (1:Bit)) h
  norm_num [conflict_eq,Matrix.one_apply] at p

end Holant.Framework.Systems
