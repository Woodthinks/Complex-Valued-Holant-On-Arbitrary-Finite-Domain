import Holant.ClassicalTyped
import Holant.ClassicalLayout

/-! Nonzero sums for all rows at a common exponent. Multiplying the
power sums before applying the moment lemma avoids repeated exclusions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.ClassicalSum
open Finset Transitions
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq
namespace Scalar
variable {σ I : Type} {D : σ → Type} [∀ t, Fintype (D t)]
    [Fintype I] [DecidableEq I] {s : I → σ} {T : Family D}
    {f g : Tuple D s → ℂ}


theorem simultaneous {X Y : Type} [Fintype X] [Fintype Y]
    (a : X → Y → ℂ) (h : ∀ x, ∃ y, a x y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card Y ^ Fintype.card X ∧
      ∀ x, ∑ y, a x y ^ n ≠ 0 := by
  choose u hu using h
  obtain ⟨n,hn,hb,he⟩ := power_sum_ne_zero
    (fun z : X → Y => ∏ x, a x (z x)) ⟨u,prod_ne_zero_iff.mpr (fun i _ => hu i)⟩
  rw [Fintype.card_fun] at hb
  have hp : ∏ x, (∑ y, a x y ^ n) ≠ 0 := by
    rw [Fintype.prod_sum]
    simpa only [Finset.prod_pow] using he
  exact ⟨n,hn,hb,fun x => prod_ne_zero_iff.mp hp x (mem_univ _)⟩

theorem eliminates (hf : T.has s f) (is : List I) : T.has s (eliminate f is) := by
  induction is with
  | nil => exact hf
  | cons i _ ih => exact T.sum ih i

def inverse : ℂ →*₀ ℂ where
  toFun := Inv.inv
  map_zero' := inv_zero
  map_one' := inv_one
  map_mul' := fun _ _ => mul_inv _ _

omit [DecidableEq I] in
theorem division (hf : T.has s f) (hg : T.has s g) : T.has s (fun x => f x / g x) := by
  have hi := T.cone hg (powerClosure_of_multiplicative (RingHom.id ℂ) (fun _ _ h => h) g inverse)
  simpa [inverse,Function.comp_def,div_eq_mul_inv] using T.mul hf hi

def loc (i : I) (u : D (s i)) (y : Tuple D s) : Tuple D s := Function.update y i u

omit [(t : σ) → Fintype (D t)] [Fintype I] in
theorem at_loc (i : I) (x y : Tuple D s) :
    Family.splice {i} x y = loc i (x i) y := by
  funext j
  by_cases h : j = i
  · subst j; simp [Family.splice,loc]
  simp [Family.splice,loc,h]

omit [(t : σ) → Fintype (D t)] [Fintype I] in
theorem same_loc (i : I) (x : Tuple D s) : loc i (x i) x = x := Function.update_eq_self _ _
end Scalar
end Holant.ClassicalSum
