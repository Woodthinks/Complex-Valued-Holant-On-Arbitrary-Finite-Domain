import Framework.HighInputs

/-! An isotropic second slot gives the same cover values as the zero
tensor. The empty cover is included in the identity. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework.Examples
open Structure BinaryFactors BinaryCode

def lifted (f : (Port → K) → ℂ) : Four D :=
  fun x => f (Prod.fst ∘ x) * ∏ p, U (x p).2

theorem cancel_one : (∑ a : K, U a * U a) = 0 := by
  rw [bit_sum]
  simp [U,Complex.I_mul_I]

theorem cancel_all {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (π : Equiv.Perm A) :
    (∑ a : A → K, ∏ j, U (a j)*U (a (π j))) = 0 := by
  have e (a : A → K) : (∏ j, U (a j)*U (a (π j))) = ∏ j, U (a j)*U (a j) := by
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Equiv.prod_comp π (fun j => U (a j))]
  simp only [e]
  rw [← Fintype.prod_sum (fun (_ : A) (a : K) => U a * U a)]
  obtain ⟨i⟩ := (inferInstance : Nonempty A)
  exact Finset.prod_eq_zero (Finset.mem_univ i) cancel_one

theorem eval_lifted (f : (Port → K) → ℂ) (i j k l : D) :
    lifted f (Cover.args i j k l) =
      f (Cover.args i.1 j.1 k.1 l.1) *
        ((U i.2 * U j.2) * (U k.2 * U l.2)) := by
  have e : Prod.fst ∘ Cover.args i j k l = Cover.args i.1 j.1 k.1 l.1 := by
    funext ⟨a,b⟩; cases a <;> cases b <;> rfl
  rw [lifted,e,Fintype.prod_prod_type,Fintype.prod_bool,Fintype.prod_bool,Fintype.prod_bool]
  simp only [Cover.args]
  ring

theorem vanishes (f : (Port → K) → ℂ) (c : Cover) [Nonempty (Fin c.n)] :
    c.value (lifted f)=0 := by
  rw [Cover.value,Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  let t := Equiv.arrowProdEquivProdArrow (Fin c.n) (fun _ => K) (fun _ => K)
  rw [← t.symm.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun x _ => ?_
  have eq (y : Fin c.n → K) (j : Fin c.n) :
      lifted f (Cover.args (t.symm (x,y) j) (t.symm (x,y) (c.π j)) (b j) (b (c.η j))) =
        (f (Cover.args (x j) (x (c.π j)) (b j).1 (b (c.η j)).1) *
          (U (b j).2*U (b (c.η j)).2)) * (U (y j)*U (y (c.π j))) := by
    rw [eval_lifted,mul_comm _ (U (b j).2*U (b (c.η j)).2),← mul_assoc]
    rfl
  simp only [eq,Finset.prod_mul_distrib]
  simp_rw [show ∀ y : Fin c.n → K, (∏ j, U (y j))*(∏ j, U (y (c.π j)))=
    (∏ j, U (y j)*U (y (c.π j))) from fun _ => Finset.prod_mul_distrib.symm]
  rw [← Finset.mul_sum,cancel_all, mul_zero]

theorem null_values (f : (Port → K) → ℂ) (c : Cover) :
    c.value (lifted f)=c.value (0 : Four D) := by
  cases isEmpty_or_nonempty (Fin c.n) with
  | inl h => simp [Cover.value]
  | inr h =>
    rw [vanishes]
    obtain ⟨i⟩ := h
    symm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.prod_eq_zero (Finset.mem_univ i) rfl

theorem null_pass (f : (Port → K) → ℂ) : Directed.PassesBase (lifted f) := by
  rw [Invariant.passes_of_values (null_values f)]
  apply passes_pairing
  apply (pairing_four_iff _).mpr
  exact ⟨{0,1},by decide,(splits_iff_minors _ _).mpr (fun _ _ => rfl)⟩

end Holant.Framework.Examples
