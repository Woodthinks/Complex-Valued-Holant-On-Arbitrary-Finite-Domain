import Holant.ChannelFlagPhases
import Holant.ClassicalDensity

/-!
# One-port moments in the matrix coordinates of a physical array
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset Matrix Pauli.Change Pauli.Change.Bundle
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Nonempty D]

abbrev focus (D : Type) [Nonempty D] (i : I) := Bundle.one (fun _ : I => D) i
abbrev rest (D : Type) [Nonempty D] (i : I) := Bundle.view (fun _ : I => D) ({i}ᶜ : Finset I)
abbrev cut (D : Type) [Nonempty D] (i : I) := (focus D i).split (rest D i) rfl

omit [Fintype D] in
theorem axis_kernel (i : I) (Z : Matrix D D ℂ) (x y : I → D) :
    kernel (axis i Z) x y =
      if (rest D i).read x = (rest D i).read y then Z (x i) (y i) else 0 := by
  by_cases he : (rest D i).read x = (rest D i).read y
  · rw [ite_eq_left he,kernel,prod_eq_single_of_mem i (mem_univ _)]
    · simp [axis]
    intro j _ hj
    have eq : x j = y j := ((rest D i).eq x y).mp he j (by simp [hj])
    rw [axis,ite_eq_right hj,eq,Matrix.one_apply_eq]
  rw [ite_eq_right he]
  obtain ⟨j,hj,hn⟩ := not_forall₂.mp (mt ((rest D i).eq x y).mpr he)
  have hji : j ≠ i := by simpa using hj
  exact prod_eq_zero (mem_univ j) (by simp [axis,hji,hn])

theorem axis_action (i : I) (Z : Matrix D D ℂ) (f : Data ℂ I D) (x : I → D) :
    action (axis i Z) f x =
      ∑ b, Z (x i) b * f ((cut D i).symm (b,(rest D i).read x)) := by
  rw [action,← (cut D i).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  have he (z) := (focus D i).read_split (rest D i) rfl b z
  rw [sum_eq_single_of_mem ((rest D i).read x) (mem_univ _)]
  · rw [axis_kernel,ite_eq_left (he _).2.symm]
    exact congrArg (fun t => Z (x i) t * _) (he _).1
  intro z _ hz
  rw [axis_kernel,(he z).2,ite_eq_right (Ne.symm hz),zero_mul]

theorem axis_pairing (i : I) (Z : Matrix D D ℂ) (f : Data ℂ I D) :
    pairing (action (axis i Z) f) (adj f) =
      ∑ a, ∑ b, Z a b * reduced f (focus D i) b a := by
  rw [pairing,← (cut D i).symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [adj,axis_action i Z f,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [reduced_entry f _ (rest D i) rfl,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have he := (focus D i).read_split (rest D i) rfl a z
  have h : ((cut D i).symm (a,z)) i = a := he.1
  rw [h,he.2,mul_comm (star _),mul_assoc]

variable {p : I → D → D} {f : Data ℂ I D}

theorem uniform_of_diagonal (a : I → D → ℂ)
    (he : ∀ i, reduced f (focus D i) = Matrix.diagonal (a i ∘ p i)) :
    Uniform p f := by
  intro i Z hZ
  rw [axis_pairing,he]
  simp only [Matrix.diagonal_apply,Function.comp_apply,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true]
  calc
    _ = ∑ t : D, (∑ j ∈ univ.filter (fun j => p i j = t), Z j j) * a i t := by
      simp only [sum_mul,sum_filter]
      rw [sum_comm]
      simp
    _ = 0 := sum_eq_zero fun t _ => by rw [hZ,zero_mul]

end Holant.Channel.Filtration.Local
