import Holant.ClassicalSignal
import Holant.ClassicalRouteLines

/-!
# Exact descent through prefix keys

The same path map may arise from many different histories. A
positive diagonal correction divides by the total multiplicity of
the histories of a key. For a controlled gate constant on each such
fibre this gives the controlled gate on the keys themselves, with
its original scalar and with no dependence on the fibre size.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display

variable {A B X I J : Type} [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {E : I → Op A} {F : J → Op B}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {R : Placement C D X}

variable {r : I → J → Prop}

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq D] [Nonempty D] in
theorem transpose {w : I → J → ℂ}
    (hg : (P.pair Q).Allows S (Reader.controlled E F w)) :
    (Q.pair P).Allows S (Reader.controlled F E (fun j i => w i j)) := by
  have he := (swap Q P).move hg
  refine Eq.mp (congrArg ((Q.pair P).Allows S) ?_) he
  ext ⟨b,a⟩ ⟨d,c⟩
  change Reader.controlled E F w (a,b) (c,d) = _
  simp only [Reader.controlled, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq A] [Fintype J] in
theorem trace_block (h : Sectors E) (w : I → ℂ) (i : I) :
    trace (Display.diag E w * E i) = w i * trace (E i) := by
  rw [Display.diag,Matrix.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Matrix.smul_mul,h.idem, Matrix.trace_smul,smul_eq_mul]
  intro j _ hj
  rw [Matrix.smul_mul,h.orth _ _ hj,smul_zero]

def countWeight (E : I → Op A) (r : I → J → Prop) (j : J) : ℂ :=
  ∑ i, if r i j then trace (E i) else 0

omit [DecidableEq A] [Fintype J] in
theorem countWeight_pos (h : Sectors E) (he : ∀ j, ∃ i, r i j) (j : J) :
    0 < countWeight E r j := by
  obtain ⟨i,hi⟩ := he j
  refine Finset.sum_pos' (fun k _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · split
    · exact (h.strict k).le
    exact le_rfl
  rw [ite_eq_left hi]
  exact h.strict i

omit [DecidableEq A] [DecidableEq B] [Fintype B] [DecidableEq D] [Nonempty D] in
theorem counts (hg : (P.pair Q).Allows S
    (Reader.controlled E F (fun i j => if r i j then 1 else 0))) :
    Q.Allows S (Display.diag F (countWeight E r)) := by
  have ht := (transpose hg).left
  refine Eq.mp (congrArg (Q.Allows S) ?_) ht
  rw [Reader.controlled,left_sum,Display.diag]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [left_sum,countWeight,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [left_smul,left_tensor,smul_smul]
  split <;> simp

omit [DecidableEq A] in
theorem transfer (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (he : ∀ j, ∃ i, r i j)
    (hg : (P.pair Q).Allows S
      (Reader.controlled E F (fun i j => if r i j then 1 else 0)))
    {U : I → Op X} {V : J → Op X} (hu : (P.pair R).Allows S (Register.control E U))
    (hv : ∀ i j, r i j → U i = V j) :
    (Q.pair R).Allows S (Register.control F V) := by
  have hs : (R.pair P).Allows S (Register.control U E) := by
    have ht := (swap R P).move hu
    refine Eq.mp (congrArg ((R.pair P).Allows S) ?_) ht
    ext ⟨a,b⟩ ⟨c,d⟩
    change Register.control E U (b,a) (d,c) = _
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,mul_comm]
  have ht := transpose hg
  rw [as_control] at ht
  have hm := overlap H ht hs
  have hm' : (Q.pair R).Allows S (Register.control F
      (fun j => countWeight E r j • V j)) := by
    refine Eq.mp (congrArg ((Q.pair R).Allows S) ?_) hm
    rw [Reader.controlled,Register.control]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,Matrix.smul_apply,trace_block h.sectors,
      countWeight,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : r i j
    · rw [ite_eq_left hi,ite_eq_left hi,hv i j hi]
      ring
    simp [hi]
  have hc : Q.Allows S (Display.diag F (fun j => (countWeight E r j)⁻¹)) := by
    rw [← diag_inv k.sectors (countWeight_pos h.sectors he)]
    exact H.supported_power _ (counts hg) _
  have hr : R.Allows S 1 := Placement.allows_one H.identity H.ports
  have hw := (hc.pair hr).mul hm'
  refine Eq.mp (congrArg ((Q.pair R).Allows S) ?_) hw
  rw [Register.control,Matrix.mul_sum,Register.control]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Display.diag,Matrix.sum_mul,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _),Matrix.smul_mul,k.sectors.idem]
  · ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul]
    have hp := (countWeight_pos h.sectors he j).ne'
    field_simp
  intro i _ hi
  rw [Matrix.smul_mul,k.sectors.orth _ _ hi,smul_zero]

end Route

end Holant.Pauli

