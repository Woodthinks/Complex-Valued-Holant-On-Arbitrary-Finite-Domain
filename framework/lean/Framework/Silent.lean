import Framework.LateLevel
import Holant.BouquetScaling

/-! An isotropic word is invisible on all covers when its mate is absent. The argument sums over just one permutation, keeping the other loop fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots Matrix
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

def letter (b : Bool) := if b then a.u else a.v

omit [DecidableEq D] [DecidableEq I] in
theorem killed (b : Bool) : (∑ i, S.U i a.u * S.U i (a.letter b))=0 := by
  change (S.Uᵀ*S.U) a.u (a.letter b)=0
  by_contra t
  have h := (S.rule _ _).mp t
  cases b
  · exact a.away h.symm
  exact a.moves h.symm

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq D] [DecidableEq I] in
theorem zero (π : Equiv.Perm A) (s : A → Bool) {i} (h : s i=true) :
    (∑ x : A → D, ∏ j, S.U (x j) (a.letter (s j))*S.U (x (π j)) (a.letter (s j)))=0 := by
  let f j d := S.U d (a.letter (s j))*S.U d (a.letter (s (π.symm j)))
  have e (x : A → D) :
      (∏ j, S.U (x j) (a.letter (s j))*S.U (x (π j)) (a.letter (s j)))=∏ j, f j (x j) := by
    rw [Finset.prod_mul_distrib]
    unfold f
    rw [Finset.prod_mul_distrib,← Equiv.prod_comp π
      (fun j => S.U (x j) (a.letter (s (π.symm j))))]
    simp only [Equiv.symm_apply_apply]
  simp only [e]
  rw [← Fintype.prod_sum f,Finset.prod_eq_zero (Finset.mem_univ i) ?_]
  unfold f
  rw [h]
  exact killed _ _

def pair (s : Bool) (i j : D) := S.U i (a.letter s)*S.U j (a.letter s)

omit [DecidableEq D] [DecidableEq I] in
theorem remove (π : Equiv.Perm A) (b c : A → ℂ) :
    (∑ x : A → D, ∏ j, (b j * a.pair true (x j) (x (π j))+
      c j * a.pair false (x j) (x (π j))))=
    ∑ x : A → D, ∏ j, c j * a.pair false (x j) (x (π j)) := by
  let f (x : A → D) (j : A) (s : Bool) :=
    (if s then b j else c j) * a.pair s (x j) (x (π j))
  have t (x j) :
      b j*a.pair true (x j) (x (π j))+c j*a.pair false (x j) (x (π j))=∑ s, f x j s :=
    (Fintype.sum_bool (f x j)).symm
  simp only [t,Fintype.prod_sum]
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _) ?_]
  · rfl
  intro s _ e
  obtain ⟨i,u⟩ := Function.ne_iff.mp e
  have h : s i=true := Bool.eq_true_of_not_eq_false u
  simp only [f,Finset.prod_mul_distrib,← Finset.mul_sum]
  unfold pair
  rw [a.zero π s h,mul_zero]

omit [DecidableEq D] [DecidableEq I] in
theorem vanished (p q : ℂ) (c : Cover) :
    c.value (p • (base (S := S) a.u : Four D)+q • base (S := S) a.v)=
      c.value (q • (base (S := S) a.v : Four D)) := by
  rw [Cover.value,Cover.value,Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have e (r : ℂ) (s : Bool) (i j k l : D) :
      (r • (base (S := S) (a.letter s) : Four D)) (Cover.args i j k l) =
      (r*a.pair s k l)*a.pair s i j := by
    rw [Pi.smul_apply,smul_eq_mul,base,word,Fintype.prod_prod_type,Fintype.prod_bool,
      Fintype.prod_bool,Fintype.prod_bool]
    simp only [Cover.args,pair]
    ring
  have l := a.remove c.π (fun j => p * a.pair true (b j) (b (c.η j)))
    (fun j => q * a.pair false (b j) (b (c.η j)))
  simp_rw [← e] at l
  exact l

end Holant.Framework.Late.Axis
