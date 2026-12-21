import Framework.FourWiring
import Framework.ChargeFlow

/-! A hyperbolic pair in two states. A bare wire has weight zero in
this grading and a strand of n copies of the first letter has weight n. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Examples
open Matrix BinaryCode Charge Letters

theorem bit_sum {R : Type} [AddCommMonoid R] (f : K → R) :
    ∑ i, f i=f 0+f 1 := Fin.sum_univ_two _

def plane : Letters K Bool where
  U := Matrix.of fun a b => if b then (if a=0 then 1 else -Complex.I) else U a
  τ := Bool.not
  inv := Bool.not_not
  size := by decide
  rule := by
    intro i j
    rw [Matrix.mul_apply,bit_sum]
    cases i <;> cases j <;> norm_num [U,Matrix.transpose_apply,Matrix.of_apply,Complex.I_mul_I]

def grade {B : Type} [Fintype B] (x : B → Bool) := (total plane.τ x).1 false

theorem wire_grade (x : Fin 2 → Bool)
    (a : plane.read x (fun z => (equal2 z : ℂ)) ≠ 0) : grade x=0 := by
  have k := Letters.wire (S := plane) x (by simpa [equal2] using a)
  rw [grade,k];rfl

def half (b : Bool) (x : Fin 4 → Bool) : Fin 2 → Bool :=
  fun i => finSumFinEquiv (if b then Sum.inr i else Sum.inl i) |> x

def twoSides : ((Fin 2 → K) × (Fin 2 → K)) ≃ (Fin 4 → K) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl _))

theorem pair_read (x : Fin 4 → Bool) :
    plane.read x (fun z => (pairs z:ℂ)) =
      plane.read (half false x) (fun z => (equal2 z:ℂ)) *
        plane.read (half true x) (fun z => (equal2 z:ℂ)) := by
  rw [read_apply,read_apply,read_apply,← twoSides.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have t : pairs (twoSides (u,v))=equal2 u*equal2 v := by
    change (if u 0=u 1 ∧ v 0=v 1 then 1 else (0:ℕ))=_
    unfold equal2;split_ifs <;> simp_all
  rw [t,Nat.cast_mul,Fin.prod_univ_four,Fin.prod_univ_two,Fin.prod_univ_two]
  change (plane.V (x 0) (u 0) * plane.V (x 1) (u 1) * plane.V (x 2) (v 0) *
    plane.V (x 3) (v 1)) * _ =
    (plane.V (x 0) (u 0)*plane.V (x 1) (u 1)*↑(equal2 u)) *
    (plane.V (x 2) (v 0)*plane.V (x 3) (v 1)*↑(equal2 v))
  ring

theorem pair_grade (x : Fin 4 → Bool)
    (n : plane.read x (fun z => (pairs z:ℂ)) ≠ 0) : grade x=0 := by
  rw [pair_read] at n
  have a := wire_grade _ (left_ne_zero_of_mul n)
  have b := wire_grade _ (right_ne_zero_of_mul n)
  have e : total plane.τ x = total plane.τ (half false x)+total plane.τ (half true x) := by
    rw [total,total,total,Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two,add_assoc _ _ (letter _ (x 3))]
    rfl
  rw [grade,e,Prod.fst_add,Pi.add_apply]
  exact (congrArg₂ (·+·) a b).trans (add_zero _)

theorem strand_grade {n : ℕ} (x : Fin n → Bool) (t : plane.read x strand ≠ 0) :
    grade x = n := by
  change plane.read x (plane.word (fun _ => false)) ≠ 0 at t
  rw [plane.delta] at t
  split at t
  next h =>
    subst x
    rw [grade,signed _ plane.inv]
    simp [number,show plane.τ false=true from rfl]
  exact (t rfl).elim

end Holant.Framework.Examples
