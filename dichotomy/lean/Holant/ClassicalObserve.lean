import Holant.ClassicalBi

/-!
# Individual coordinate observations

The equality gate on one physical register can be used with an
unrestricted copy of that position inside a larger product of
registers. Restricting to the displayed subspace gives the observation
of precisely that tuple coordinate, including repeated observations.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional Change Assembly

variable {I : Type} [Fintype I] [DecidableEq I]
  {B J : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
  [∀ i, Fintype (J i)] [∀ i, DecidableEq (B i)] [∀ i, DecidableEq (J i)]
  {E : ∀ i, J i → Op (B i)}

def arm (E : ∀ i, J i → Op (B i)) (i : I) (p : J i) :=
  kron (select (Function.update (fun j => (1 : Op (B j))) i (E i p)) {i})

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Fintype (B i)] in
theorem arm_entry (E : ∀ i, J i → Op (B i)) (i : I) (p : J i) (x y : Config B) :
    arm E i p x y = E i p (x i) (y i) *
      (1 : Op (Change.Slice B {i}ᶜ)) ((Change.Bundle.view B {i}ᶜ).read x)
        ((Change.Bundle.view B {i}ᶜ).read y) := by
  rw [arm,select_one,Function.update_self,Matrix.one_apply]
  split <;> simp

omit [∀ i, Fintype (J i)] [∀ i, Nonempty (B i)] in
theorem arm_hit (h : ∀ i, Sectors (E i)) (i : I) (p : J i) (x : Config J) :
    arm E i p * family E x = if p = x i then family E x else 0 := by
  rw [arm,family,kron_mul]
  by_cases he : p = x i
  · rw [ite_eq_left he]
    apply congrArg kron
    funext j
    by_cases hj : j = i
    · subst j
      simp [select,he,(h i).idem]
    simp [select,hj]
  rw [ite_eq_right he]
  ext a b
  rw [kron,Matrix.of_apply,Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [select,(h i).orth _ _ he])

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Bundle C} {S : Set (Gate G D)}
  {P : ∀ i, Placement C D (B i)}

omit [∀ i, DecidableEq (J i)] in
theorem joint_code (H : Physical S) (h : ∀ i, Code S (P i) (E i)) :
    Code S (arena P) (family E) :=
  ⟨family_sectors (fun i => (h i).sectors),copied_family H (fun i => (h i).copy)⟩

omit [∀ i, DecidableEq (J i)] in
theorem arms (H : Physical S) (h : ∀ i, Code S (P i) (E i)) (i : I) :
    ((arena P).pair (P i)).Allows S (Register.control (arm E i) (E i)) := by
  let T := space P {i}ᶜ
  let e := (Change.Bundle.one B i).split (Change.Bundle.view B {i}ᶜ) rfl
  have ho : Placement.Order (arena P) ((P i).pair T) e :=
    (single P i).split_order (view P _)
  have hl : Placement.Order (((P i).pair T).pair (P i)) (((P i).pair (P i)).pair T)
      (Mixing.across _ _ _) :=
    ((assoc _ _ _).seq ((same _).parallel (swap _ _))).seq (assoc _ _ _).inverse
  have hi : T.Allows S 1 := Placement.allows_one H.identity H.ports
  have hr := ((ho.parallel (same _)).seq hl).move ((h i).copy.pair hi)
  refine Eq.mp (congrArg (((arena P).pair (P i)).Allows S) ?_) hr
  ext ⟨x,a⟩ ⟨y,b⟩
  change Register.control (E i) (E i) (x i,a) (y i,b) *
      (1 : Op (Change.Slice B {i}ᶜ)) _ _ = _
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul,arm_entry]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem observe (H : Physical S) (h : ∀ i, Code S (P i) (E i)) (i : I) :
    ((arena P).pair (P i)).Allows S (Register.control (family E) (fun x => E i (x i))) := by
  have hi : (P i).Allows S 1 := Placement.allows_one H.identity H.ports
  have he := (arms H h i).mul (((joint_code H h).one H).pair hi)
  refine Eq.mp (congrArg (((arena P).pair (P i)).Allows S) ?_) he
  rw [diag_one]
  have hs : (∑ x, family E x) ⊗ₖ (1 : Op (B i)) =
      ∑ x, family E x ⊗ₖ (1 : Op (B i)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  rw [hs,Matrix.mul_sum,Register.control,Register.control]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_mul,Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _)]
  · rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,arm_hit (fun j => (h j).sectors),
      ite_eq_left rfl]
  intro p _ hn
  rw [← Matrix.mul_kronecker_mul,arm_hit (fun j => (h j).sectors),ite_eq_right hn,
    Matrix.zero_kronecker]

end Display

end Holant.Pauli

